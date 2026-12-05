module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Cruz-Zamorano,
   "Characterization of finite shift via Herglotz's representation", arXiv:2407.10664 (v1),
   https://arxiv.org/abs/2407.10664, DOI: https://doi.org/10.1016/j.jmaa.2024.128883. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.HalfPlaneIteration.AngularRegularity
public import PaperLib.Dynamics.Complex.HalfPlaneIteration.FiniteShift

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Preliminaries on Parabolic Half-Plane Dynamics and Herglotz Tail Decomposition

Formalizes the preliminary results of Sections 1 and 2 of Francisco J. Cruz-Zamorano,
*Characterization of finite shift via Herglotz's representation* (`arXiv:2407.10664v1`,
`main.tex`), together with the Herglotz half-line kernel
decompositions and quarter-plane tail decay used throughout Section 3, all proved under standard
Lean axioms.

## Main declarations

- Section 1 & 2 preliminary results:
  `denjoy_wolff_uhp_theorem`, `nontangential_escape_and_multiplier`,
  `herglotz_uhp_representation`, `parabolic_at_inf_iff_herglotz`, `herglotz_parameters_unique`,
  `finiteShift_basepoint_indep`, `finiteShift_disc_iff_uhp`,
  `pseudoHyperbolic_step_antitone_and_zero_indep`, `pommerenke_orbit_step_theorem`,
  `finiteShift_imp_positiveHyperbolicStep`, `exists_infiniteShift_and_positiveHyperbolicStep`.
- Paper Herglotz quantities and cases:
  `herglotzDrift`, `herglotzTail`, `herglotzNegMeasure`, `herglotzPosWeightedMeasure`,
  `herglotzTildeShift`, `herglotzNegPart`, `herglotzPosPart`,
  `FiniteShiftHerglotzCaseI`, `FiniteShiftHerglotzCaseII`.
- Integrability, reflection symmetries, and quarter-plane tail decay:
  `integrable_abs_of_caseI`, `integrable_abs_of_caseII`,
  `eq_add_herglotzDrift_add_herglotzTail`, `uhpReflect_iterate`,
  `isFiniteShiftUHP_uhpReflect_iff`, `finiteShiftHerglotzCaseI_uhpReflect_iff`,
  `tendsto_herglotzTail_quarterPlane`, `exists_quarterPlane_norm_herglotzTail_lt`.

## Source correspondence

In `main.tex` (`arXiv:2407.10664v1`):

- `\label{thm:DW}` (lines 54–63): `denjoy_wolff_uhp_theorem`,
  `nontangential_escape_and_multiplier`.
- `\label{thm:Herglotz}`, `\label{eq:Herglotz}` (lines 65–78): `herglotz_uhp_representation`,
  `herglotz_parameters_unique`, `parabolic_at_inf_iff_herglotz`.
- `\label{def:shift}`, Remark 1.4, & disc formulation (lines 81–88, 120):
  `finiteShift_basepoint_indep`, `finiteShift_disc_iff_uhp`.
- Section 2 (`\label{sec:preliminaries}`,
  lines 133–155): `pseudoHyperbolic_step_antitone_and_zero_indep`,
  `pommerenke_orbit_step_theorem`, `finiteShift_imp_positiveHyperbolicStep`,
  `exists_infiniteShift_and_positiveHyperbolicStep`.
- Section 3 Herglotz decompositions & quarter-plane decay (lines 99–104, 214–220, 276–278):
  `FiniteShiftHerglotzCaseI`, `FiniteShiftHerglotzCaseII`, `herglotzDrift`, `herglotzTail`,
  `herglotzNegMeasure`, `herglotzPosWeightedMeasure`, `herglotzTildeShift`, `herglotzNegPart`,
  `herglotzPosPart`, `tendsto_herglotzTail_quarterPlane`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10664

open Complex Filter MeasureTheory Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate OnePoint

/-! ### Section 1 & Section 2: Denjoy–Wolff, Herglotz, Shift, and Hyperbolic Step -/

/-- For any non-elliptic holomorphic self-map `f` of `ℍ`, there exists a unique boundary
Denjoy–Wolff point `τ ∈ ℝ ∪ {∞}` to which `f^[n]` converges locally uniformly on `ℍ` in the
spherical topology (and locally uniformly in `ℂ` when `τ ∈ ℝ`, or uniformly to `∞` on compact
subsets of `ℍ` when `τ = ∞`). -/
theorem denjoy_wolff_uhp_theorem {f : ℂ → ℂ} (hf : IsNonEllipticUHP f) :
    ∃! τ : OnePoint ℂ,
      (τ = ∞ ∨ ∃ t : ℝ, τ = ((t : ℂ) : OnePoint ℂ)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ OnePoint.homeomorphSphere (f^[n] z : OnePoint ℂ))
        (fun _ ↦ OnePoint.homeomorphSphere τ) atTop upperHalfPlaneSet ∧
      (∀ t : ℝ, τ = ((t : ℂ) : OnePoint ℂ) →
        TendstoLocallyUniformlyOn (fun n z ↦ f^[n] z) (fun _ ↦ (t : ℂ)) atTop upperHalfPlaneSet) ∧
      (τ = ∞ → ∀ K ⊆ upperHalfPlaneSet, IsCompact K → ∀ M : ℝ,
        ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, M < ‖f^[n] z‖) :=
  Complex.denjoy_wolff_uhp hf

/-- If `f` is non-elliptic on `ℍ` with Denjoy–Wolff point at `∞`, then `f(z) → ∞`
nontangentially as `z → ∞` and `f(z) / z → λ` nontangentially for a unique multiplier `λ ≥ 1`
(`uhpInfMultiplier f`). -/
theorem nontangential_escape_and_multiplier {f : ℂ → ℂ} (hf : IsNonEllipticUHP f)
    (hinf : uhpDenjoyWolffPt f = ∞) :
    1 ≤ uhpInfMultiplier f ∧
      HasUHPInfNontangentialEscape f ∧
      HasUHPInfNontangentialLimit (fun z ↦ f z / z) (uhpInfMultiplier f : ℂ) ∧
      (IsParabolicAtInf f ↔ uhpInfMultiplier f = 1) := by
  refine ⟨hf.one_le_uhpInfMultiplier hinf, hf.tendsto_infty_nontangential hinf,
    hf.tendsto_div_id_uhpInfMultiplier hinf, ⟨fun hp ↦ hp.uhpInfMultiplier_eq_one, fun h1 ↦ ?_⟩⟩
  refine isParabolicAtInf_iff.mpr ⟨hf, hinf, ?_⟩
  simpa [h1] using hf.tendsto_div_id_uhpInfMultiplier hinf

/-- **Herglotz representation on `ℍ`**: every holomorphic self-map `f : ℍ → ℍ` can be written
uniquely as `f(z) = α z + β + ∫_ℝ (1 + tz)/(t - z) dμ(t)` on `ℍ` with `α ≥ 0`, `β ∈ ℝ`, and a
finite positive Borel measure `μ` on `ℝ`. -/
theorem herglotz_uhp_representation {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    (∃ (α β : ℝ) (μ : Measure ℝ), 0 ≤ α ∧ IsFiniteMeasure μ ∧
      ∀ z ∈ upperHalfPlaneSet,
        f z = (α : ℂ) * z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ) ∧
      ∀ {α₁ α₂ β₁ β₂ : ℝ} {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
        (∀ z ∈ upperHalfPlaneSet,
          (α₁ : ℂ) * z + (β₁ : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₁ =
            (α₂ : ℂ) * z + (β₂ : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₂) →
        α₁ = α₂ ∧ β₁ = β₂ ∧ μ₁ = μ₂ := by
  refine ⟨?_, fun h ↦ Complex.herglotz_representation_unique h⟩
  obtain ⟨μ, α, hμ, hα, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hd fun z hz ↦ (hm hz).le
  refine ⟨α, (f I).re, μ, hα, hμ, fun z hz ↦ ?_⟩
  rw [hrep z hz]
  ring

/-- Uniqueness of the Herglotz–Nevanlinna parameters `(α, β, μ)` for holomorphic functions on
`ℍ`. -/
theorem herglotz_parameters_unique {α₁ α₂ β₁ β₂ : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ z ∈ upperHalfPlaneSet,
      (α₁ : ℂ) * z + (β₁ : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₁ =
        (α₂ : ℂ) * z + (β₂ : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₂) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ μ₁ = μ₂ :=
  Complex.herglotz_representation_unique h

/-- A holomorphic self-map `f : ℍ → ℍ` is parabolic with Denjoy–Wolff point at infinity if and
only if `f(z) = z + β + ∫_ℝ (1 + tz)/(t - z) dμ(t)` on `ℍ` for a real constant `β` and a finite
positive Borel measure `μ` on `ℝ`, not both zero. -/
theorem parabolic_at_inf_iff_herglotz {f : ℂ → ℂ} :
    IsParabolicAtInf f ↔
      ∃ (β : ℝ) (μ : Measure ℝ), IsFiniteMeasure μ ∧ (β ≠ 0 ∨ μ ≠ 0) ∧
        ∀ z ∈ upperHalfPlaneSet, f z = z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ :=
  Complex.isParabolicAtInf_iff_exists_herglotz

/-- Basepoint independence of finite and infinite shift for parabolic self-maps of `ℍ` at `∞`. -/
theorem finiteShift_basepoint_indep {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    ((IsFiniteShiftUHP f ∨ IsInfiniteShiftUHP f) ∧ ¬ (IsFiniteShiftUHP f ∧ IsInfiniteShiftUHP f)) ∧
      (IsFiniteShiftUHP f ↔ ∀ z₀ ∈ upperHalfPlaneSet,
        BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im)) ∧
      (IsInfiniteShiftUHP f ↔ ∃ z₀ ∈ upperHalfPlaneSet,
        ¬ BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im)) := by
  have hdich := hf.finiteShift_or_infiniteShift
  have hfs_all : IsFiniteShiftUHP f ↔
      ∀ z₀ ∈ upperHalfPlaneSet, BddAbove (Set.range fun n : ℕ ↦ (f^[n] z₀).im) := by
    refine ⟨fun hfs z₀ hz₀ ↦ hfs.bddAbove_im_iterate hz₀, fun hall ↦ ?_⟩
    have hI : I ∈ upperHalfPlaneSet := by change 0 < I.im; simp
    exact isFiniteShiftUHP_iff.mpr ⟨hf, I, hI, hall I hI⟩
  refine ⟨hdich, hfs_all, ?_⟩
  have hI : I ∈ upperHalfPlaneSet := by change 0 < I.im; simp
  refine ⟨fun hinf ↦ ⟨I, hI, (isInfiniteShiftUHP_iff.mp hinf).2 I hI⟩, ?_⟩
  rintro ⟨z₀, hz₀, hunb⟩
  rcases hdich.1 with hfs | hinf
  · exact absurd (hfs.bddAbove_im_iterate hz₀) hunb
  · exact hinf

/-- Equivalence between finite/infinite shift on the unit disc (horodisk avoidance at `τ ∈ ∂𝔻`)
and finite/infinite shift of the Cayley conjugate on `ℍ`. -/
theorem finiteShift_disc_iff_uhp {g : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hm : MapsTo g (ball 0 1) (ball 0 1)) :
    (IsFiniteShiftDiscAt g τ ↔ IsFiniteShiftUHP (discToUHPConj τ g)) ∧
      (IsInfiniteShiftDiscAt g τ ↔ IsInfiniteShiftUHP (discToUHPConj τ g)) := by
  have hfs := Complex.isFiniteShiftDiscAt_iff_isFiniteShiftUHP hτ hd hm
  have hpar := Complex.isParabolicDiscAt_iff_isParabolicAtInf hτ hd hm
  refine ⟨hfs, ⟨fun hinf ↦ ?_, fun hinf ↦ ?_⟩⟩
  · have hg_par : IsParabolicDiscAt g τ := (isInfiniteShiftDiscAt_iff.mp hinf).1
    have hf_par : IsParabolicAtInf (discToUHPConj τ g) := hpar.mp hg_par
    rcases hf_par.finiteShift_or_infiniteShift.1 with hfs_f | hinf_f
    · exact absurd ⟨hfs.mpr hfs_f, hinf⟩ hg_par.finiteShift_or_infiniteShift.2
    · exact hinf_f
  · have hf_par : IsParabolicAtInf (discToUHPConj τ g) := (isInfiniteShiftUHP_iff.mp hinf).1
    have hg_par : IsParabolicDiscAt g τ := hpar.mpr hf_par
    rcases hg_par.finiteShift_or_infiniteShift.1 with hfs_g | hinf_g
    · exact absurd ⟨hfs.mp hfs_g, hinf⟩ hf_par.finiteShift_or_infiniteShift.2
    · exact hinf_g

/-- Monotonicity of the pseudo-hyperbolic step sequence `ρ(f^{n+1}(z₀), f^n(z₀))` and basepoint
independence of zero hyperbolic step for parabolic self-maps of `ℍ` at `∞`. -/
theorem pseudoHyperbolic_step_antitone_and_zero_indep {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    Antitone (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) ∧
      (IsZeroHyperbolicStepUHP f ↔
        Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0)) ∧
      (IsZeroHyperbolicStepUHP f ↔ ∀ w ∈ upperHalfPlaneSet,
        Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] w) (f^[n] w)) atTop (𝓝 0)) :=
  ⟨hf.antitone_uhpPseudoHyperbolicDist_iterate hz₀,
    hf.isZeroHyperbolicStepUHP_iff_tendsto_at hz₀,
    ⟨fun hz ↦ hz.forall_tendsto_zero,
      fun hall ↦ isZeroHyperbolicStepUHP_iff.mpr ⟨hf, z₀, hz₀, hall z₀ hz₀⟩⟩⟩

/-- Pommerenke's step theorem on `ℍ`: existence of `b = lim_{n→∞} (x_{n+1} - x_n) / y_n ∈ ℝ`,
characterization `b = 0 ↔ IsZeroHyperbolicStepUHP f`, and `z_{n+1} / z_n → 1`,
`y_{n+1} / y_n → 1`. -/
theorem pommerenke_orbit_step_theorem {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im)
        atTop (𝓝 (uhpPommerenkeStep f z₀)) ∧
      (uhpPommerenkeStep f z₀ = 0 ↔ IsZeroHyperbolicStepUHP f) ∧
      Tendsto (fun n : ℕ ↦ f^[n + 1] z₀ / f^[n] z₀) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).im / (f^[n] z₀).im) atTop (𝓝 1) :=
  ⟨hf.tendsto_step_quot_uhpPommerenkeStep hz₀,
    hf.uhpPommerenkeStep_eq_zero_iff_isZeroHyperbolicStepUHP hz₀,
    hf.tendsto_iterate_succ_div hz₀,
    hf.tendsto_im_iterate_succ_div hz₀⟩

/-- Every parabolic self-map of `ℍ` of finite shift at `∞` has positive hyperbolic step. -/
theorem finiteShift_imp_positiveHyperbolicStep {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f) :
    IsPositiveHyperbolicStepUHP f :=
  hf.isPositiveHyperbolicStepUHP

/-- There exist parabolic self-maps of `ℍ` at `∞` of infinite shift and positive hyperbolic step
(for instance `z ↦ z + √z`). -/
theorem exists_infiniteShift_and_positiveHyperbolicStep :
    ∃ f : ℂ → ℂ, IsInfiniteShiftUHP f ∧ IsPositiveHyperbolicStepUHP f :=
  Complex.exists_isInfiniteShiftUHP_and_isPositiveHyperbolicStepUHP

/-! ### Section 3: Herglotz Drift, Half-Line Kernel Decompositions, and Cases (i)/(ii) -/

/-- The asymptotic horizontal drift `β - ∫_ℝ t dμ(t)` associated with the Herglotz parameters
`(β, μ)` of `f`. -/
noncomputable def herglotzDrift (f : ℂ → ℂ) : ℝ :=
  uhpHerglotzShift f - ∫ t : ℝ, t ∂(uhpHerglotzMeasure f)

/-- Definitional formula for `herglotzDrift`. -/
theorem herglotzDrift_def (f : ℂ → ℂ) :
    herglotzDrift f = uhpHerglotzShift f - ∫ t : ℝ, t ∂(uhpHerglotzMeasure f) := by rfl

/-- The Herglotz tail integral `p(z) = ∫_ℝ (1 + t^2) / (t - z) dμ(t)`. -/
noncomputable def herglotzTail (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂(uhpHerglotzMeasure f)

/-- Definitional formula for `herglotzTail`. -/
theorem herglotzTail_def (f : ℂ → ℂ) :
    herglotzTail f = fun z ↦
      ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂(uhpHerglotzMeasure f) := by rfl

@[simp]
theorem herglotzTail_apply (f : ℂ → ℂ) (z : ℂ) :
    herglotzTail f z =
      ∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ∂(uhpHerglotzMeasure f) := by rfl

/-- The restricted nonpositive-axis Herglotz measure `ω = μ|_{(-∞, 0]}`. -/
noncomputable def herglotzNegMeasure (f : ℂ → ℂ) : Measure ℝ :=
  (uhpHerglotzMeasure f).restrict (Iic 0)

/-- Definitional formula for `herglotzNegMeasure`. -/
theorem herglotzNegMeasure_def (f : ℂ → ℂ) :
    herglotzNegMeasure f = (uhpHerglotzMeasure f).restrict (Iic 0) := by rfl

/-- `herglotzNegMeasure f` is a finite measure on `ℝ`. -/
local instance instIsFiniteMeasureHerglotzNegMeasure (f : ℂ → ℂ) :
    IsFiniteMeasure (herglotzNegMeasure f) := by
  rw [herglotzNegMeasure_def]
  infer_instance

/-- The weighted positive-axis measure `dν(t) = (1 + t^2) 1_{(0, +∞)}(t) dμ(t)`. -/
noncomputable def herglotzPosWeightedMeasure (f : ℂ → ℂ) : Measure ℝ :=
  ((uhpHerglotzMeasure f).restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (1 + t ^ 2))

/-- Definitional formula for `herglotzPosWeightedMeasure`. -/
theorem herglotzPosWeightedMeasure_def (f : ℂ → ℂ) :
    herglotzPosWeightedMeasure f =
      ((uhpHerglotzMeasure f).restrict (Ioi 0)).withDensity
        (fun t ↦ ENNReal.ofReal (1 + t ^ 2)) := by rfl

/-- The modified shift constant `β̃ = β - ∫_{(0, +∞)} t dμ(t)`. -/
noncomputable def herglotzTildeShift (f : ℂ → ℂ) : ℝ :=
  uhpHerglotzShift f - ∫ t in Ioi (0 : ℝ), t ∂(uhpHerglotzMeasure f)

/-- Definitional formula for `herglotzTildeShift`. -/
theorem herglotzTildeShift_def (f : ℂ → ℂ) :
    herglotzTildeShift f =
      uhpHerglotzShift f - ∫ t in Ioi (0 : ℝ), t ∂(uhpHerglotzMeasure f) := by rfl

/-- The nonpositive-axis Herglotz component `p₁(z) = ∫_ℝ (1 + tz)/(t - z) dω(t)`. -/
noncomputable def herglotzNegPart (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(herglotzNegMeasure f)

/-- Definitional formula for `herglotzNegPart`. -/
theorem herglotzNegPart_def (f : ℂ → ℂ) :
    herglotzNegPart f = fun z ↦
      ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(herglotzNegMeasure f) := by rfl

@[simp]
theorem herglotzNegPart_apply (f : ℂ → ℂ) (z : ℂ) :
    herglotzNegPart f z = ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(herglotzNegMeasure f) := by rfl

/-- The positive-axis Cauchy component `p₀(z) = ∫_ℝ (t - z)⁻¹ dν(t)`. -/
noncomputable def herglotzPosPart (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(herglotzPosWeightedMeasure f)

/-- Definitional formula for `herglotzPosPart`. -/
theorem herglotzPosPart_def (f : ℂ → ℂ) :
    herglotzPosPart f = fun z ↦ ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(herglotzPosWeightedMeasure f) := by rfl

@[simp]
theorem herglotzPosPart_apply (f : ℂ → ℂ) (z : ℂ) :
    herglotzPosPart f z = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(herglotzPosWeightedMeasure f) := by rfl

/-- First Herglotz regime for finite shift (positive horizontal drift):
`∫_{(-∞,0)} |t| dμ(t) < +∞`, `∫_{(0,+∞)} t^2 dμ(t) < +∞`, and `β > ∫_ℝ t dμ(t)`. -/
def FiniteShiftHerglotzCaseI (f : ℂ → ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f) ∧
    IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f) ∧
    ∫ t : ℝ, t ∂(uhpHerglotzMeasure f) < uhpHerglotzShift f

/-- Definitional formula for `FiniteShiftHerglotzCaseI`. -/
theorem finiteShiftHerglotzCaseI_def (f : ℂ → ℂ) :
    FiniteShiftHerglotzCaseI f ↔
      IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f) ∧
        IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f) ∧
        ∫ t : ℝ, t ∂(uhpHerglotzMeasure f) < uhpHerglotzShift f := by rfl

@[simp, grind =]
theorem finiteShiftHerglotzCaseI_iff {f : ℂ → ℂ} :
    FiniteShiftHerglotzCaseI f ↔
      IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f) ∧
        IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f) ∧
        ∫ t : ℝ, t ∂(uhpHerglotzMeasure f) < uhpHerglotzShift f := by rfl

/-- Second Herglotz regime for finite shift (negative horizontal drift):
`∫_{(-∞,0)} t^2 dμ(t) < +∞`, `∫_{(0,+∞)} |t| dμ(t) < +∞`, and `β < ∫_ℝ t dμ(t)`. -/
def FiniteShiftHerglotzCaseII (f : ℂ → ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ t ^ 2) (Iio 0) (uhpHerglotzMeasure f) ∧
    IntegrableOn (fun t : ℝ ↦ |t|) (Ioi 0) (uhpHerglotzMeasure f) ∧
    uhpHerglotzShift f < ∫ t : ℝ, t ∂(uhpHerglotzMeasure f)

/-- Definitional formula for `FiniteShiftHerglotzCaseII`. -/
theorem finiteShiftHerglotzCaseII_def (f : ℂ → ℂ) :
    FiniteShiftHerglotzCaseII f ↔
      IntegrableOn (fun t : ℝ ↦ t ^ 2) (Iio 0) (uhpHerglotzMeasure f) ∧
        IntegrableOn (fun t : ℝ ↦ |t|) (Ioi 0) (uhpHerglotzMeasure f) ∧
        uhpHerglotzShift f < ∫ t : ℝ, t ∂(uhpHerglotzMeasure f) := by rfl

@[simp, grind =]
theorem finiteShiftHerglotzCaseII_iff {f : ℂ → ℂ} :
    FiniteShiftHerglotzCaseII f ↔
      IntegrableOn (fun t : ℝ ↦ t ^ 2) (Iio 0) (uhpHerglotzMeasure f) ∧
        IntegrableOn (fun t : ℝ ↦ |t|) (Ioi 0) (uhpHerglotzMeasure f) ∧
        uhpHerglotzShift f < ∫ t : ℝ, t ∂(uhpHerglotzMeasure f) := by rfl

/-! ### Moment Integrability, Reflection Symmetries, and Quarter-Plane Tail Decay -/

private lemma integrableOn_abs_of_integrableOn_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s : Set ℝ} (hsq : IntegrableOn (fun t : ℝ ↦ t ^ 2) s μ) :
    IntegrableOn (fun t : ℝ ↦ |t|) s μ := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) s μ := integrableOn_const (by simp)
  exact (h1.add hsq).mono' continuous_abs.measurable.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_abs]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t])

private lemma integrable_abs_of_halfline {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) μ)
    (hpos : IntegrableOn (fun t : ℝ ↦ |t|) (Ioi 0) μ) :
    Integrable (fun t : ℝ ↦ |t|) μ := by
  rw [← integrableOn_univ]
  have hzero : IntegrableOn (fun t : ℝ ↦ |t|) ({0} : Set ℝ) μ := by
    refine (integrableOn_const (C := (0 : ℝ)) (by simp)).congr_fun ?_ (measurableSet_singleton 0)
    intro t ht; simp [mem_singleton_iff.mp ht]
  have huniv : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
    ext t; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  rw [huniv]
  exact hneg.union (hzero.union hpos)

/-- Under the moment hypotheses `∫_{(-∞,0)} |t| dμ < ∞` and `∫_{(0,+∞)} t^2 dμ < ∞`, both `|t|`
and `t` are integrable on `ℝ` with respect to `uhpHerglotzMeasure f`. -/
theorem integrable_abs_of_neg_abs_pos_sq {f : ℂ → ℂ}
    (hneg : IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f))
    (hpos_sq : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f)) :
    Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f) ∧
      Integrable (fun t : ℝ ↦ t) (uhpHerglotzMeasure f) := by
  have hpos := integrableOn_abs_of_integrableOn_sq hpos_sq
  have habs := integrable_abs_of_halfline hneg hpos
  exact ⟨habs, habs.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun t ↦ le_rfl)⟩

/-- `FiniteShiftHerglotzCaseI f` implies `∫_ℝ |t| dμ(t) < +∞` and `herglotzDrift f > 0`. -/
theorem integrable_abs_of_caseI {f : ℂ → ℂ} (h : FiniteShiftHerglotzCaseI f) :
    Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f) ∧ 0 < herglotzDrift f := by
  obtain ⟨hneg, hpos_sq, hlt⟩ := finiteShiftHerglotzCaseI_iff.mp h
  exact ⟨(integrable_abs_of_neg_abs_pos_sq hneg hpos_sq).1, by rw [herglotzDrift_def]; linarith⟩

/-- `FiniteShiftHerglotzCaseII f` implies `∫_ℝ |t| dμ(t) < +∞` and `herglotzDrift f < 0`. -/
theorem integrable_abs_of_caseII {f : ℂ → ℂ} (h : FiniteShiftHerglotzCaseII f) :
    Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f) ∧ herglotzDrift f < 0 := by
  obtain ⟨hneg_sq, hpos, hlt⟩ := finiteShiftHerglotzCaseII_iff.mp h
  have hneg := integrableOn_abs_of_integrableOn_sq hneg_sq
  exact ⟨integrable_abs_of_halfline hneg hpos, by rw [herglotzDrift_def]; linarith⟩

/-- Decomposition `f(z) = z + (β - ∫_ℝ t dμ(t)) + p(z)` for `z ∈ ℍ` when `∫_ℝ |t| dμ(t) < +∞`. -/
theorem eq_add_herglotzDrift_add_herglotzTail {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    (hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    f z = z + (herglotzDrift f : ℂ) + herglotzTail f z := by
  simpa only [herglotzDrift_def, herglotzTail_apply] using
    (uhpHerglotz_sub_eq_add_tail hf hmom).1 z hz

/-- Iterates of `Complex.uhpReflect f` satisfy `(uhpReflect f)^[n] (-conj z) = -conj (f^[n] z)`. -/
theorem uhpReflect_iterate (f : ℂ → ℂ) :
    ∀ (n : ℕ) (z : ℂ), (Complex.uhpReflect f)^[n] (-starRingEnd ℂ z) = -starRingEnd ℂ (f^[n] z)
  | 0, z => by simp
  | n + 1, z => by
      rw [Function.iterate_succ_apply', uhpReflect_iterate f n z, Complex.uhpReflect_def,
        map_neg, neg_neg, Complex.conj_conj, Function.iterate_succ_apply']

/-- `Complex.uhpReflect f` has finite shift if and only if `f` has finite shift. -/
theorem isFiniteShiftUHP_uhpReflect_iff {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    IsFiniteShiftUHP (Complex.uhpReflect f) ↔ IsFiniteShiftUHP f := by
  have href := hf.uhpReflect.1
  constructor
  · rintro ⟨_, w₀, hw₀, hbd⟩
    refine ⟨hf, -starRingEnd ℂ w₀, by change 0 < (-starRingEnd ℂ w₀).im; simpa using hw₀, ?_⟩
    obtain ⟨M, hM⟩ := hbd
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hw : -starRingEnd ℂ (-starRingEnd ℂ w₀) = w₀ := by simp
    have heq := congrArg Complex.im (uhpReflect_iterate f n (-starRingEnd ℂ w₀))
    rw [hw] at heq
    simp only [neg_im, conj_im, neg_neg] at heq
    change (f^[n] (-starRingEnd ℂ w₀)).im ≤ M
    rw [← heq]
    exact hM ⟨n, rfl⟩
  · rintro ⟨_, z₀, hz₀, hbd⟩
    refine ⟨href, -starRingEnd ℂ z₀, by change 0 < (-starRingEnd ℂ z₀).im; simpa using hz₀, ?_⟩
    obtain ⟨M, hM⟩ := hbd
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have heq := congrArg Complex.im (uhpReflect_iterate f n z₀)
    simp only [neg_im, conj_im, neg_neg] at heq
    change ((Complex.uhpReflect f)^[n] (-starRingEnd ℂ z₀)).im ≤ M
    rw [heq]
    exact hM ⟨n, rfl⟩

/-- Reflection reverses `herglotzDrift` when `∫_ℝ |t| dμ(t) < +∞`. -/
theorem herglotzDrift_uhpReflect {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    herglotzDrift (Complex.uhpReflect f) = -herglotzDrift f := by
  obtain ⟨_, hβ, hμ⟩ := hf.uhpReflect
  rw [herglotzDrift_def, herglotzDrift_def, hβ, hμ]
  have hint : ∫ t : ℝ, t ∂((uhpHerglotzMeasure f).map Neg.neg) =
      -∫ t : ℝ, t ∂(uhpHerglotzMeasure f) := by
    have hmap := integral_map (μ := uhpHerglotzMeasure f) (φ := (Neg.neg : ℝ → ℝ))
      measurable_neg.aemeasurable (f := fun t : ℝ ↦ t) measurable_id.aestronglyMeasurable
    exact hmap.trans (integral_neg _)
  linarith

/-- Reflection exchanges `FiniteShiftHerglotzCaseI` and `FiniteShiftHerglotzCaseII`. -/
theorem finiteShiftHerglotzCaseI_uhpReflect_iff {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    FiniteShiftHerglotzCaseI (Complex.uhpReflect f) ↔ FiniteShiftHerglotzCaseII f := by
  obtain ⟨_, hβ, hμ⟩ := hf.uhpReflect
  have hpre_iio : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext t; simp
  have hpre_ioi : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext t; simp
  have hmeas_emb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := Homeomorph.neg ℝ |>.measurableEmbedding
  have hint_abs : IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) ((uhpHerglotzMeasure f).map Neg.neg) ↔
      IntegrableOn (fun t : ℝ ↦ |t|) (Ioi 0) (uhpHerglotzMeasure f) := by
    rw [IntegrableOn, IntegrableOn, Measure.restrict_map measurable_neg measurableSet_Iio,
      hpre_iio, hmeas_emb.integrable_map_iff]
    simp [Function.comp_def]
  have hint_sq : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) ((uhpHerglotzMeasure f).map Neg.neg) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ 2) (Iio 0) (uhpHerglotzMeasure f) := by
    rw [IntegrableOn, IntegrableOn, Measure.restrict_map measurable_neg measurableSet_Ioi,
      hpre_ioi, hmeas_emb.integrable_map_iff]
    simp [Function.comp_def]
  have hint_id : ∫ t : ℝ, t ∂((uhpHerglotzMeasure f).map Neg.neg) =
      -∫ t : ℝ, t ∂(uhpHerglotzMeasure f) := by
    have hmap := integral_map (μ := uhpHerglotzMeasure f) (φ := (Neg.neg : ℝ → ℝ))
      measurable_neg.aemeasurable (f := fun t : ℝ ↦ t) measurable_id.aestronglyMeasurable
    exact hmap.trans (integral_neg _)
  rw [finiteShiftHerglotzCaseI_iff, finiteShiftHerglotzCaseII_iff, hβ, hμ, hint_abs, hint_sq,
    hint_id]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, by linarith⟩⟩

private lemma norm_sub_ge_im (t : ℝ) (z : ℂ) : |z.im| ≤ ‖(t : ℂ) - z‖ := by
  simpa using Complex.abs_im_le_norm ((t : ℂ) - z)

private lemma norm_sub_ge_re (t : ℝ) (z : ℂ) : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by
  simpa using Complex.abs_re_le_norm ((t : ℂ) - z)

private lemma quarterPlane_neg_bound {t : ℝ} (ht : t ≤ 0) {z : ℂ} (hx : 1 ≤ z.re) :
    ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)‖ ≤ 1 + |t| := by
  have h1t : 0 ≤ 1 + t ^ 2 := by positivity
  have hden_pos : 0 < z.re + |t| := by linarith [abs_nonneg t]
  have hden_le : z.re + |t| ≤ ‖(t : ℂ) - z‖ := by
    have hre := norm_sub_ge_re t z
    have hsub : |t - z.re| = z.re + |t| := by
      rw [abs_of_neg (by linarith), abs_of_nonpos ht]; ring
    rwa [hsub] at hre
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1t]
  calc (1 + t ^ 2) / ‖(t : ℂ) - z‖
      ≤ (1 + t ^ 2) / (z.re + |t|) := div_le_div_of_nonneg_left h1t hden_pos hden_le
    _ ≤ 1 + |t| := by
        rw [div_le_iff₀ hden_pos]
        nlinarith [abs_nonneg t, sq_abs t]

/-- **Quarter-plane tail decay**: when `∫_{(-∞,0)} |t| dμ(t) < +∞` and `∫_{(0,+∞)} t^2 dμ(t) < +∞`,
the Herglotz tail `herglotzTail f z = ∫_ℝ (1 + t^2)/(t - z) dμ(t)` converges to `0` as
`z.re → +∞` uniformly on `{z ∈ ℂ | b ≤ z.im}` for every `b > 0`. -/
theorem tendsto_herglotzTail_quarterPlane {f : ℂ → ℂ}
    (hneg : IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f))
    (hpos_sq : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (herglotzTail f) (comap Complex.re atTop ⊓ 𝓟 {z : ℂ | b ≤ z.im}) (𝓝 0) := by
  let μ := uhpHerglotzMeasure f
  let F : Filter ℂ := comap Complex.re atTop ⊓ 𝓟 {z : ℂ | b ≤ z.im}
  let bound : ℝ → ℝ :=
    (Iic (0 : ℝ)).indicator (fun t ↦ 1 + |t|) +
      (Ioi (0 : ℝ)).indicator (fun t ↦ (1 + t ^ 2) / b)
  have hneg_iic : IntegrableOn (fun t : ℝ ↦ 1 + |t|) (Iic 0) μ := by
    have hzero : IntegrableOn (fun t : ℝ ↦ |t|) ({0} : Set ℝ) μ := by
      refine (integrableOn_const (C := (0 : ℝ)) (by simp)).congr_fun ?_ (measurableSet_singleton 0)
      intro t ht; simp [mem_singleton_iff.mp ht]
    have hiic : (Iic (0 : ℝ)) = Iio 0 ∪ {0} := Iio_union_right.symm
    exact (integrableOn_const (by simp)).add (hiic ▸ hneg.union hzero)
  have hpos_int : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) / b) (Ioi 0) μ :=
    ((integrableOn_const (by simp)).add hpos_sq).div_const b
  have hbound_int : Integrable bound μ :=
    (integrable_indicator_iff measurableSet_Iic).mpr hneg_iic |>.add
      ((integrable_indicator_iff measurableSet_Ioi).mpr hpos_int)
  have hev_re : ∀ᶠ z in F, 1 ≤ z.re ∧ b ≤ z.im := by
    refine eventually_inf_principal.mpr ?_
    filter_upwards [Filter.preimage_mem_comap (eventually_ge_atTop (1 : ℝ))] with z hz hzim
    exact ⟨hz, hzim⟩
  have hmeas : ∀ᶠ z in F,
      AEStronglyMeasurable (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)) μ := by
    filter_upwards [hev_re] with z ⟨_, hzim⟩
    refine Continuous.aestronglyMeasurable ?_
    fun_prop (disch := intro t h; have := congrArg Complex.im h; simp at this; linarith)
  have hdom : ∀ᶠ z in F, ∀ᵐ t ∂μ,
      ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)‖ ≤ bound t := by
    filter_upwards [hev_re] with z ⟨hzre, hzim⟩
    refine ae_of_all _ fun t ↦ ?_
    rcases le_or_gt t 0 with ht | ht
    · have hm : t ∈ Iic (0 : ℝ) := ht
      have hn : t ∉ Ioi (0 : ℝ) := not_lt.mpr ht
      change ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)‖ ≤
        (Iic (0 : ℝ)).indicator (fun t ↦ 1 + |t|) t +
          (Ioi (0 : ℝ)).indicator (fun t ↦ (1 + t ^ 2) / b) t
      rw [indicator_of_mem hm, indicator_of_notMem hn, add_zero]
      exact quarterPlane_neg_bound ht hzre
    · have hm : t ∈ Ioi (0 : ℝ) := ht
      have hn : t ∉ Iic (0 : ℝ) := not_le.mpr ht
      change ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)‖ ≤
        (Iic (0 : ℝ)).indicator (fun t ↦ 1 + |t|) t +
          (Ioi (0 : ℝ)).indicator (fun t ↦ (1 + t ^ 2) / b) t
      rw [indicator_of_notMem hn, indicator_of_mem hm, zero_add]
      have h1t : 0 ≤ 1 + t ^ 2 := by positivity
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1t]
      refine div_le_div_of_nonneg_left h1t hb ?_
      exact hzim.trans ((le_abs_self _).trans (norm_sub_ge_im t z))
  have hpt : ∀ᵐ t ∂μ,
      Tendsto (fun z : ℂ ↦ ((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z)) F (𝓝 0) := by
    refine ae_of_all _ fun t ↦ tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm_atTop : Tendsto (fun z : ℂ ↦ ‖(t : ℂ) - z‖) F atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      refine eventually_inf_principal.mpr ?_
      filter_upwards [Filter.preimage_mem_comap (eventually_ge_atTop (|t| + M))] with z hz _
      have hz' : |t| + M ≤ z.re := hz
      have hre := norm_sub_ge_re t z
      have h1 : M ≤ z.re - t := by linarith [le_abs_self t]
      have h2 : z.re - t ≤ |t - z.re| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hdiv := (tendsto_const_nhds (x := |1 + t ^ 2|)).div_atTop hnorm_atTop
    exact hdiv.congr fun z ↦ by rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [herglotzTail_def]
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hpt

/-- Quarter-plane `ε`-`A` form of `tendsto_herglotzTail_quarterPlane`. -/
theorem exists_quarterPlane_norm_herglotzTail_lt {f : ℂ → ℂ}
    (hneg : IntegrableOn (fun t : ℝ ↦ |t|) (Iio 0) (uhpHerglotzMeasure f))
    (hpos_sq : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) (uhpHerglotzMeasure f))
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, A ≤ z.re → b ≤ z.im → ‖herglotzTail f z‖ < ε := by
  have htend := tendsto_herglotzTail_quarterPlane hneg hpos_sq hb
  have hev := (Metric.tendsto_nhds.mp htend ε hε)
  rw [eventually_inf_principal, Filter.eventually_comap] at hev
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hev
  refine ⟨max A₀ 1, by positivity, fun z hzre hzim ↦ ?_⟩
  have hd := hA₀ z.re ((le_max_left A₀ 1).trans hzre) z rfl hzim
  simpa [dist_zero_right] using hd

end Papers.arxiv_2407_10664
