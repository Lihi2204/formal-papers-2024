module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.FrechetMetric
public import Papers.arxiv_2402_14671.OpenDisk
public import PaperLib.Topology.CompactOpen.CompactSeminorm
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Topology.Algebra.IsUniformGroup.Subring

/-!
# Preliminaries on $\mathrm{Hol}(\mathbb{D})$, Fréchet Metrics, and Operators

Foundational carriers and operator preliminaries for Chalendar--Oger--Partington, *Linear
isometries of $\mathrm{Hol}(\mathbb{D})$* (`arXiv:2402.14671`,
`main.tex`, Sections 1 and 3): `HolOpenDisk`, `HolUnitDisc`,
Fréchet/De Wilde invertibility, disk function API, identity principles, holomorphic logarithms,
zero factoring, Taylor coefficients, `discSeminorm` / `discExhaustionSeminorm`, Fréchet metric
isometries, standard operators (`compOp`, `mulOp`, `weightedCompOp`, `rotIsoOp`), `IsHolIsometry`,
`AreSimilar`, `pointSpectrum`, periodicity, and `\label{Lemme - ACC}`.

## Main declarations

- `Papers.arxiv_2402_14671.HolOpenDisk`, `Papers.arxiv_2402_14671.HolUnitDisc`,
  `Papers.arxiv_2402_14671.holSubtypeLM`,
  `Papers.arxiv_2402_14671.instIsFrechetSpaceHolOpenDisk`,
  `Papers.arxiv_2402_14671.isUnit_iff_bijective`
- `Papers.arxiv_2402_14671.HolOpenDisk.ext_ball`, `Papers.arxiv_2402_14671.ofDisc`,
  `Papers.arxiv_2402_14671.extendDisc`, `Papers.arxiv_2402_14671.eqOn_of_accPt_ball`,
  `Papers.arxiv_2402_14671.eqOn_of_eventuallyEq_ball`,
  `Papers.arxiv_2402_14671.exists_holOpenDisk_exp_eq`,
  `Papers.arxiv_2402_14671.exists_eq_pow_mul_ne_zero`, `Papers.arxiv_2402_14671.monom`
- `Papers.arxiv_2402_14671.discSeminorm`, `Papers.arxiv_2402_14671.discExhaustionRadius`,
  `Papers.arxiv_2402_14671.discExhaustionSeminorm`,
  `Papers.arxiv_2402_14671.withSeminorms_discExhaustionSeminorm`,
  `Papers.arxiv_2402_14671.frechetMinDistOne_isometry_iff`,
  `Papers.arxiv_2402_14671.frechetQuotDistOne_isometry_iff`,
  `Papers.arxiv_2402_14671.isometry_holMinDist_iff`,
  `Papers.arxiv_2402_14671.isometry_holQuotDist_iff`
- `Papers.arxiv_2402_14671.compOp`, `Papers.arxiv_2402_14671.mulOp`,
  `Papers.arxiv_2402_14671.weightedCompOp`, `Papers.arxiv_2402_14671.rotIsoOp`,
  `Papers.arxiv_2402_14671.IsHolIsometry`, `Papers.arxiv_2402_14671.AreSimilar`,
  `Papers.arxiv_2402_14671.pointSpectrum`, `Papers.arxiv_2402_14671.IsPeriodicRotation`,
  `Papers.arxiv_2402_14671.IsAperiodicRotation`,
  `Papers.arxiv_2402_14671.isAperiodicRotation_exp_iff`,
  `Papers.arxiv_2402_14671.isCompOp_iff_map_monom`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`, Sections 1 & 3):
  - Section 1 (`1 - 1/p` seminorms): `Papers.arxiv_2402_14671.discExhaustionRadius`,
    `Papers.arxiv_2402_14671.discExhaustionSeminorm`,
    `Papers.arxiv_2402_14671.withSeminorms_discExhaustionSeminorm`.
  - `\label{Lemme - Isométrie Fréchet}`:
    `Papers.arxiv_2402_14671.frechetMinDistOne_isometry_iff`,
    `Papers.arxiv_2402_14671.isometry_holMinDist_iff`.
  - Line 226 quotient-metric lemma:
    `Papers.arxiv_2402_14671.frechetQuotDistOne_isometry_iff`,
    `Papers.arxiv_2402_14671.isometry_holQuotDist_iff`.
  - `\label{Lemme - ACC}`: `Papers.arxiv_2402_14671.isCompOp_iff_map_monom`.
  - `\label{Def - Similaire}`: `Papers.arxiv_2402_14671.AreSimilar`.
  - `\label{Def - Périodique et apériodique}`: `Papers.arxiv_2402_14671.IsPeriodicRotation`,
    `Papers.arxiv_2402_14671.IsAperiodicRotation`.
  - Section 1 & 3 operators and point spectrum: `Papers.arxiv_2402_14671.compOp`,
    `Papers.arxiv_2402_14671.mulOp`, `Papers.arxiv_2402_14671.weightedCompOp`,
    `Papers.arxiv_2402_14671.rotIsoOp`, `Papers.arxiv_2402_14671.pointSpectrum`.

## Formalization Notes

- In `main.tex` Section 1 (lines 170, 179, 231) and `\label{Def - Périodique et apériodique}`
  (lines 705--706), $\mathbb{N}$ follows the French convention $\{1, 2, \dots\}$ (`ℕ+` / `0 < n`),
  whereas $\mathbb{N}_0 = \{0, 1, 2, \dots\}$ (`ℕ`). Thus `discExhaustionRadius` is indexed by
  `ℕ+` (avoiding `1 - 1 / 0 = 1`), and periodicity/aperiodicity quantify over `0 < n`.
- The quotient-metric lemma at line 226 is proved under standard Lean axioms via
  `FrechetMetric.lean` moment matching rather than Hardy-space reproducing kernels and
  almost-periodic functions.
-/

@[expose] public section

namespace Papers.arxiv_2402_14671

open Complex Filter PaperLib Set Topology
open scoped ComplexOrder NNReal

/-! ### 1. `HolOpenDisk`, shortcut instances, Fréchet structure, and De Wilde invertibility -/

/-- Holomorphic functions on `Metric.ball 0 r` with the compact-open topology. -/
abbrev HolOpenDisk (r : ℝ) : Type :=
  ↥(TauCeti.holomorphicFunctions (ProbabilityTheory.openDisk r))

/-- The Fréchet algebra $\mathrm{Hol}(\mathbb{D})$ of holomorphic functions on the open unit disk.
-/
abbrev HolUnitDisc : Type := HolOpenDisk 1

/-- Additive commutative group structure on `HolOpenDisk r`. -/
noncomputable scoped instance instAddCommGroupHolOpenDisk (r : ℝ) :
    AddCommGroup (HolOpenDisk r) :=
  inferInstanceAs (AddCommGroup (TauCeti.holomorphicFunctions (ProbabilityTheory.openDisk r)))

/-- Additive commutative monoid structure on `HolOpenDisk r`. -/
noncomputable scoped instance instAddCommMonoidHolOpenDisk (r : ℝ) :
    AddCommMonoid (HolOpenDisk r) :=
  (instAddCommGroupHolOpenDisk r).toAddCommMonoid

/-- Complex vector space structure on `HolOpenDisk r`. -/
noncomputable scoped instance instModuleHolOpenDisk (r : ℝ) : Module ℂ (HolOpenDisk r) :=
  inferInstanceAs (Module ℂ (TauCeti.holomorphicFunctions (ProbabilityTheory.openDisk r)))

/-- Commutative ring structure on `HolOpenDisk r`. -/
noncomputable scoped instance instCommRingHolOpenDisk (r : ℝ) : CommRing (HolOpenDisk r) :=
  inferInstanceAs (CommRing (TauCeti.holomorphicFunctions (ProbabilityTheory.openDisk r)))

/-- Complex algebra structure on `HolOpenDisk r`. -/
noncomputable scoped instance instAlgebraHolOpenDisk (r : ℝ) : Algebra ℂ (HolOpenDisk r) :=
  inferInstanceAs (Algebra ℂ (TauCeti.holomorphicFunctions (ProbabilityTheory.openDisk r)))

/-- Topological additive group structure on `HolOpenDisk r`. -/
scoped instance instIsTopologicalAddGroupHolOpenDisk (r : ℝ) :
    IsTopologicalAddGroup (HolOpenDisk r) :=
  @IsTopologicalRing.isTopologicalAddGroup (HolOpenDisk r) _ _ inferInstance

/-- Continuous addition on `HolOpenDisk r`. -/
scoped instance instContinuousAddHolOpenDisk (r : ℝ) : ContinuousAdd (HolOpenDisk r) :=
  (instIsTopologicalAddGroupHolOpenDisk r).toContinuousAdd

/-- Continuous complex scalar multiplication on `HolOpenDisk r`. -/
scoped instance instContinuousSMulHolOpenDisk (r : ℝ) : ContinuousSMul ℂ (HolOpenDisk r) :=
  inferInstanceAs (ContinuousSMul ℂ (TauCeti.holomorphicFunctions (ProbabilityTheory.openDisk r)))

/-- Uniform additive group structure on `HolOpenDisk r`. -/
scoped instance instIsUniformAddGroupHolOpenDisk (r : ℝ) : IsUniformAddGroup (HolOpenDisk r) := by
  have : LocallyCompactSpace (ProbabilityTheory.openDisk r) :=
    (ProbabilityTheory.openDisk r).isOpen.locallyCompactSpace
  let f : C(ProbabilityTheory.openDisk r, ℂ) →+
      UniformOnFun (ProbabilityTheory.openDisk r) ℂ {K | IsCompact K} :=
    { toFun := ContinuousMap.toUniformOnFunIsCompact, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : IsUniformAddGroup C(ProbabilityTheory.openDisk r, ℂ) :=
    IsUniformInducing.isUniformAddGroup f
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing
  exact (TauCeti.holomorphicFunctions (ProbabilityTheory.openDisk r)).toSubring.isUniformAddGroup

/-- Canonical `ℂ`-linear inclusion of `HolOpenDisk r` into `C(ProbabilityTheory.openDisk r, ℂ)`. -/
def holSubtypeLM (r : ℝ) : HolOpenDisk r →ₗ[ℂ] C(ProbabilityTheory.openDisk r, ℂ) where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem holSubtypeLM_def (r : ℝ) :
    (holSubtypeLM r : HolOpenDisk r → C(ProbabilityTheory.openDisk r, ℂ)) = Subtype.val := rfl

@[simp, grind =]
theorem holSubtypeLM_apply (r : ℝ) (f : HolOpenDisk r) : holSubtypeLM r f = f.val := rfl

/-- `HolOpenDisk r` is a complex Fréchet space in the compact-open topology. -/
scoped instance instIsFrechetSpaceHolOpenDisk (r : ℝ) : IsFrechetSpace ℂ (HolOpenDisk r) := by
  have : LocallyCompactSpace (ProbabilityTheory.openDisk r) :=
    (ProbabilityTheory.openDisk r).isOpen.locallyCompactSpace
  have hws := ContinuousMap.withSeminorms_exhaustionSeminorm (X := ProbabilityTheory.openDisk r) ℂ ℂ
  have hind : Topology.IsInducing (holSubtypeLM r) := Topology.IsInducing.subtypeVal
  exact IsFrechetSpace.of_withSeminorms (hind.withSeminorms hws)

/-- A continuous `ℂ`-linear endomorphism of `HolOpenDisk r` is a unit iff it is bijective. -/
theorem isUnit_iff_bijective {r : ℝ} (T : HolOpenDisk r →L[ℂ] HolOpenDisk r) :
    IsUnit T ↔ Function.Bijective T := by
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(↑U⁻¹ : HolOpenDisk r →L[ℂ] HolOpenDisk r) y, ?_⟩⟩
    · have h' := congrArg (fun z ↦ (↑U⁻¹ : HolOpenDisk r →L[ℂ] HolOpenDisk r) z) h
      change ((↑U⁻¹ * ↑U : HolOpenDisk r →L[ℂ] HolOpenDisk r) x) =
        ((↑U⁻¹ * ↑U : HolOpenDisk r →L[ℂ] HolOpenDisk r) y) at h'
      simpa using h'
    · change ((↑U * ↑U⁻¹ : HolOpenDisk r →L[ℂ] HolOpenDisk r) y) = y; simp
  · intro hbij
    have : WebbedSpace ℂ (HolOpenDisk r) := by
      have := (instIsFrechetSpaceHolOpenDisk r).firstCountableTopology
      have := (instIsFrechetSpaceHolOpenDisk r).completeSpace
      exact WebbedSpace.of_complete_firstCountable_polynormable
    have : LocallyConvexSpace ℝ (HolOpenDisk r) := IsFrechetSpace.locallyConvexSpace (𝕜 := ℂ)
    have : FirstCountableTopology (HolOpenDisk r) :=
      (instIsFrechetSpaceHolOpenDisk r).firstCountableTopology
    have : BaireSpace (HolOpenDisk r) := IsFrechetSpace.baireSpace (𝕜 := ℂ)
    let le : HolOpenDisk r ≃ₗ[ℂ] HolOpenDisk r := LinearEquiv.ofBijective T.toLinearMap hbij
    let h : HolOpenDisk r ≃ₜ HolOpenDisk r := le.toEquiv.toHomeomorphOfContinuousOpen
      T.continuous (T.isOpenMap_of_webbedSpace hbij.surjective)
    refine ⟨⟨T, { toLinearMap := le.symm.toLinearMap, cont := h.symm.continuous }, ?_, ?_⟩, rfl⟩
    · ext1 x; exact le.apply_symm_apply x
    · ext1 x; exact le.symm_apply_apply x

/-! ### 2. Disk function API, identity principle, holomorphic logarithms, and zero factoring -/

/-- Construct an element of `HolOpenDisk r` from a function holomorphic on `Metric.ball 0 r`. -/
noncomputable def ofDisc {r : ℝ} (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) :
    HolOpenDisk r :=
  TauCeti.HolomorphicFunctions.of (ProbabilityTheory.openDisk r) g hg

theorem ofDisc_def {r : ℝ} (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) :
    ofDisc g hg = TauCeti.HolomorphicFunctions.of (ProbabilityTheory.openDisk r) g hg := rfl

@[simp, grind =]
theorem ofDisc_apply {r : ℝ} (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    (z : ProbabilityTheory.openDisk r) : (ofDisc g hg).val z = g z :=
  TauCeti.HolomorphicFunctions.of_apply g hg z

/-- Canonical extension of `f : HolOpenDisk r` to `ℂ → ℂ` (vanishing off `Metric.ball 0 r`). -/
noncomputable def extendDisc {r : ℝ} (f : HolOpenDisk r) : ℂ → ℂ :=
  TauCeti.HolomorphicFunctions.extend f

theorem extendDisc_def {r : ℝ} (f : HolOpenDisk r) :
    extendDisc f = TauCeti.HolomorphicFunctions.extend f := rfl

@[simp, grind =]
theorem extendDisc_apply {r : ℝ} (f : HolOpenDisk r) (z : ProbabilityTheory.openDisk r) :
    extendDisc f z = f.val z := TauCeti.HolomorphicFunctions.extend_apply f z

@[simp]
theorem extendDisc_apply_of_not_mem {r : ℝ} (f : HolOpenDisk r) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) r) : extendDisc f z = 0 :=
  TauCeti.HolomorphicFunctions.extend_apply_of_not_mem f hz

@[simp, grind =]
theorem extendDisc_ofDisc_of_mem {r : ℝ} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    extendDisc (ofDisc g hg) z = g z := by
  rw [extendDisc_def, TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hz⟩, ofDisc_def]
  exact TauCeti.HolomorphicFunctions.of_apply g hg ⟨z, hz⟩

/-- Differentiability of `extendDisc f` on `Metric.ball 0 r`. -/
theorem differentiableOn_extendDisc {r : ℝ} (f : HolOpenDisk r) :
    DifferentiableOn ℂ (extendDisc f) (Metric.ball 0 r) :=
  TauCeti.HolomorphicFunctions.differentiableOn_extend f

@[simp, grind =]
theorem extendDisc_zero {r : ℝ} (z : ℂ) : extendDisc (0 : HolOpenDisk r) z = 0 := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) r
  · rw [extendDisc_apply _ ⟨z, hz⟩]; rfl
  · exact extendDisc_apply_of_not_mem 0 hz

@[simp, grind =]
theorem extendDisc_one {r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    extendDisc (1 : HolOpenDisk r) z = 1 :=
  (extendDisc_apply (1 : HolOpenDisk r) ⟨z, hz⟩).trans rfl

@[simp, grind =]
theorem extendDisc_add {r : ℝ} (f g : HolOpenDisk r) (z : ℂ) :
    extendDisc (f + g) z = extendDisc f z + extendDisc g z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) r
  · rw [extendDisc_apply _ ⟨z, hz⟩, extendDisc_apply _ ⟨z, hz⟩, extendDisc_apply _ ⟨z, hz⟩]; rfl
  · simp [hz]

@[simp, grind =]
theorem extendDisc_neg {r : ℝ} (f : HolOpenDisk r) (z : ℂ) :
    extendDisc (-f) z = -extendDisc f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) r
  · rw [extendDisc_apply _ ⟨z, hz⟩, extendDisc_apply _ ⟨z, hz⟩]; rfl
  · simp [hz]

@[simp, grind =]
theorem extendDisc_sub {r : ℝ} (f g : HolOpenDisk r) (z : ℂ) :
    extendDisc (f - g) z = extendDisc f z - extendDisc g z := by
  rw [sub_eq_add_neg, extendDisc_add, extendDisc_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem extendDisc_smul {r : ℝ} (c : ℂ) (f : HolOpenDisk r) (z : ℂ) :
    extendDisc (c • f) z = c * extendDisc f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) r
  · rw [extendDisc_apply _ ⟨z, hz⟩, extendDisc_apply _ ⟨z, hz⟩]; rfl
  · simp [hz]

@[simp, grind =]
theorem extendDisc_mul {r : ℝ} (f g : HolOpenDisk r) (z : ℂ) :
    extendDisc (f * g) z = extendDisc f z * extendDisc g z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) r
  · rw [extendDisc_apply _ ⟨z, hz⟩, extendDisc_apply _ ⟨z, hz⟩, extendDisc_apply _ ⟨z, hz⟩]; rfl
  · simp [hz]

@[simp, grind =]
theorem extendDisc_pow {r : ℝ} (f : HolOpenDisk r) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) : extendDisc (f ^ n) z = extendDisc f z ^ n := by
  induction n with
  | zero => simp [hz]
  | succ n ih => rw [pow_succ, pow_succ, extendDisc_mul, ih]

private lemma extendDisc_finset_sum {r : ℝ} {ι : Type*} (s : Finset ι) (f : ι → HolOpenDisk r)
    (z : ℂ) : extendDisc (∑ i ∈ s, f i) z = ∑ i ∈ s, extendDisc (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, extendDisc_add, ih]

/-- Two elements of `HolOpenDisk r` whose extensions agree on `Metric.ball 0 r` are equal. -/
theorem HolOpenDisk.ext_ball {r : ℝ} {f g : HolOpenDisk r}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, extendDisc f z = extendDisc g z) : f = g := by
  apply Subtype.ext; ext z; simpa only [extendDisc_apply] using h z.1 z.2

/-- Identity principle on `Metric.ball 0 r` from eventual equality near `z₀ ∈ Metric.ball 0 r`. -/
theorem eqOn_of_eventuallyEq_ball {r : ℝ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 r) (hfg : f =ᶠ[𝓝 z₀] g) : Set.EqOn f g (Metric.ball 0 r) :=
  (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) r).isPreconnected hz₀ hfg

/-- Identity principle on `Metric.ball 0 r` from an accumulation point `z₀ ∈ Metric.ball 0 r`. -/
theorem eqOn_of_accPt_ball {r : ℝ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 r) (hacc : AccPt z₀ (𝓟 {z : ℂ | f z = g z})) :
    Set.EqOn f g (Metric.ball 0 r) :=
  (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) r).isPreconnected hz₀
    (by simpa [frequently_nhdsWithin_iff, and_comm] using accPt_iff_frequently.mp hacc)

/-- Identity principle for `HolOpenDisk r` from eventual equality near a point of the disk. -/
theorem eq_of_eventuallyEq_ball {r : ℝ} {f g : HolOpenDisk r} {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) r) (hfg : extendDisc f =ᶠ[𝓝 z₀] extendDisc g) : f = g :=
  HolOpenDisk.ext_ball <| eqOn_of_eventuallyEq_ball
    (differentiableOn_extendDisc f) (differentiableOn_extendDisc g) hz₀ hfg

/-- Identity principle for `HolOpenDisk r` from an accumulation point in the disk. -/
theorem eq_of_accPt_ball {r : ℝ} {f g : HolOpenDisk r} {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) r)
    (hacc : AccPt z₀ (𝓟 {z : ℂ | extendDisc f z = extendDisc g z})) : f = g :=
  HolOpenDisk.ext_ball <|
    eqOn_of_accPt_ball (differentiableOn_extendDisc f) (differentiableOn_extendDisc g) hz₀ hacc

/-- Every zero-free `f : HolOpenDisk r` admits a holomorphic logarithm on `Metric.ball 0 r`. -/
theorem exists_holOpenDisk_exp_eq {r : ℝ} (f : HolOpenDisk r)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, extendDisc f z ≠ 0) :
    ∃ L : HolOpenDisk r, ∀ z ∈ Metric.ball (0 : ℂ) r,
      Complex.exp (extendDisc L z) = extendDisc f z := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, fun z hz ↦ False.elim (absurd (Metric.mem_ball.mp hz)
      (not_lt.mpr (hr.trans dist_nonneg)))⟩
  · have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) r) :=
      have : ContractibleSpace (Metric.ball (0 : ℂ) r) :=
        (convex_ball (0 : ℂ) r).contractibleSpace (Metric.nonempty_ball.mpr hr)
      SimplyConnectedSpace.ofContractible _
    obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball
      (differentiableOn_extendDisc f) (by rintro ⟨z, hz, hfz⟩; exact hf z hz hfz)
    exact ⟨ofDisc L hLd, fun z hz ↦ by rw [extendDisc_ofDisc_of_mem L hLd hz]; exact hLeq hz⟩

/-- Every nonzero `f : HolOpenDisk r` (`0 < r`) factors as `z ^ k * extendDisc g z` with
`extendDisc g 0 ≠ 0`. -/
theorem exists_eq_pow_mul_ne_zero {r : ℝ} (hr : 0 < r) {f : HolOpenDisk r} (hf : f ≠ 0) :
    ∃ (k : ℕ) (g : HolOpenDisk r), extendDisc g 0 ≠ 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, extendDisc f z = z ^ k * extendDisc g z := by
  let F : ℂ → ℂ := extendDisc f
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 r) :=
    TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  obtain ⟨w, hw, hFw⟩ : ∃ w ∈ Metric.ball (0 : ℂ) r, F w ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hf (HolOpenDisk.ext_ball fun z hz ↦ by simp [F, hzero z hz])
  have hord : analyticOrderAt F 0 ≠ ⊤ := fun htop ↦ hFw <|
    hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) r).isPreconnected h0
      (analyticOrderAt_eq_top.mp htop) hw
  let k : ℕ := analyticOrderNatAt F 0
  obtain ⟨g₀, hg₀a, hg₀0, hFg₀⟩ := (hFa 0 h0).analyticOrderAt_ne_top.mp hord
  let q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ F z / z ^ k) (Metric.ball 0 r)
  have hqm : MeromorphicOn (fun z ↦ F z / z ^ k) (Metric.ball 0 r) :=
    hFa.meromorphicOn.div (analyticOnNhd_id.pow k).meromorphicOn
  have hqnf : MeromorphicNFOn q (Metric.ball 0 r) := meromorphicNFOn_toMeromorphicNFOn _ _
  have hq0 : meromorphicOrderAt q 0 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm h0]
    have hdiv : (fun z ↦ F z / z ^ k) =ᶠ[𝓝[≠] (0 : ℂ)] g₀ := by
      filter_upwards [self_mem_nhdsWithin, hFg₀.filter_mono nhdsWithin_le_nhds] with z hz hFz
      rw [hFz, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero k hz)]
    rw [meromorphicOrderAt_congr hdiv, hg₀a.meromorphicOrderAt_eq]
    simp [hg₀a.analyticOrderAt_eq_zero.mpr hg₀0]
  have hqa : AnalyticOnNhd ℂ q (Metric.ball 0 r) := fun z hz ↦
    (hqnf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      by_cases hz0 : z = 0
      · subst hz0; rw [hq0]
      · rw [meromorphicOrderAt_toMeromorphicNFOn hqm hz]
        exact ((hFa z hz).div (analyticAt_id.pow k) (pow_ne_zero k hz0)).meromorphicOrderAt_nonneg
  let g : HolOpenDisk r := ofDisc q hqa.differentiableOn
  refine ⟨k, g, ?_, fun z hz ↦ ?_⟩
  · simpa [g, extendDisc_ofDisc_of_mem _ _ h0] using (hqnf h0).meromorphicOrderAt_eq_zero_iff.mp hq0
  · have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = w ^ k * q w := Filter.Eventually.frequently <| by
      filter_upwards [self_mem_nhdsWithin, hqm.toMeromorphicNFOn_eq_self_on_nhdsNE h0] with
        w hw hqw
      rw [show q w = F w / w ^ k from hqw, mul_div_cancel₀ _ (pow_ne_zero k hw)]
    have heq := hFa.eqOn_of_preconnected_of_frequently_eq ((analyticOnNhd_id.pow k).mul hqa)
      (convex_ball 0 r).isPreconnected h0 hfreq
    simpa [g, F, extendDisc_ofDisc_of_mem _ _ hz] using heq hz

/-! ### 3. Monomials and Taylor coefficients -/

/-- The coordinate monomial `z ↦ z ^ n` on `HolOpenDisk r`. -/
noncomputable def monom (r : ℝ) (n : ℕ) : HolOpenDisk r :=
  ofDisc (fun z : ℂ ↦ z ^ n) (Differentiable.differentiableOn (differentiable_id.pow n))

theorem monom_def (r : ℝ) (n : ℕ) :
    monom r n =
      ofDisc (fun z : ℂ ↦ z ^ n) (Differentiable.differentiableOn (differentiable_id.pow n)) := rfl

@[simp, grind =]
theorem extendDisc_monom {r : ℝ} (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    extendDisc (monom r n) z = z ^ n := extendDisc_ofDisc_of_mem _ _ hz

@[simp] theorem monom_zero (r : ℝ) : monom r 0 = 1 :=
  HolOpenDisk.ext_ball fun z hz ↦ by simp [hz]

@[simp] theorem monom_mul (r : ℝ) (m n : ℕ) : monom r m * monom r n = monom r (m + n) :=
  HolOpenDisk.ext_ball fun z hz ↦ by simp [hz, pow_add]

@[simp] theorem monom_pow (r : ℝ) (m n : ℕ) : (monom r m) ^ n = monom r (m * n) :=
  HolOpenDisk.ext_ball fun z hz ↦ by simp [hz, pow_mul]

/-- The `k`-th Taylor coefficient of `monom r n` (`0 < r`) is `1` for `k = n` and `0` otherwise. -/
theorem taylorCoeff_monom {r : ℝ} (hr : 0 < r) (k n : ℕ) :
    ProbabilityTheory.taylorCoeff k (monom r n) = if k = n then 1 else 0 := by
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ n) (ProbabilityTheory.openDisk r) :=
    Differentiable.differentiableOn (differentiable_id.pow n)
  rw [monom_def, ofDisc_def]
  change ProbabilityTheory.taylorCoeff k
      (TauCeti.HolomorphicFunctions.of (ProbabilityTheory.openDisk r) (fun z : ℂ ↦ z ^ n) hg) =
    if k = n then (1 : ℂ) else 0
  rw [ProbabilityTheory.taylorCoeff_of hr, iteratedDeriv_fun_pow_zero]
  by_cases h : k = n <;> simp [h, Nat.factorial_ne_zero]

/-- Cauchy product formula for the `k`-th Taylor coefficient of a product in `HolOpenDisk r`. -/
theorem taylorCoeff_mul {r : ℝ} (hr : 0 < r) (k : ℕ) (f g : HolOpenDisk r) :
    ProbabilityTheory.taylorCoeff k (f * g) =
      ∑ i ∈ Finset.range (k + 1),
        ProbabilityTheory.taylorCoeff i f * ProbabilityTheory.taylorCoeff (k - i) g := by
  have h0 : (0 : ℂ) ∈ ProbabilityTheory.openDisk r := by simpa using hr
  have hf : ContDiffAt ℂ k (extendDisc f) 0 :=
    (TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f 0 h0).contDiffAt
  have hg : ContDiffAt ℂ k (extendDisc g) 0 :=
    (TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) g 0 h0).contDiffAt
  have hmul : extendDisc (f * g) =ᶠ[𝓝 0] extendDisc f * extendDisc g := by
    filter_upwards [(ProbabilityTheory.openDisk r).isOpen.mem_nhds h0] with z _; simp
  simp only [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def]
  rw [hmul.iteratedDeriv_eq, iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (k.factorial : ℂ) =
      (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hik).symm
  have hci0 : (k.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  rw [hchoose]; field_simp [hci0, hi0, hki0]

/-- Taylor coefficients of `z ↦ extendDisc f (c * z)` when `‖c‖ ≤ 1`. -/
theorem taylorCoeff_comp_smul {r : ℝ} (hr : 0 < r) (f : HolOpenDisk r) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (k : ℕ) :
    ProbabilityTheory.taylorCoeff k
        (ofDisc (fun z ↦ extendDisc f (c * z))
          ((differentiableOn_extendDisc f).comp
            (differentiable_const c |>.mul differentiable_id).differentiableOn
            fun z hz ↦ by
              simpa [Metric.mem_ball, dist_zero_right, norm_mul] using
                (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt
                  (by simpa [Metric.mem_ball, dist_zero_right] using hz))) =
      c ^ k * ProbabilityTheory.taylorCoeff k f := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hfc : ContDiffOn ℂ k (extendDisc f) (Metric.ball 0 r) :=
    (TauCeti.HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f).contDiffOn
      Metric.isOpen_ball.uniqueDiffOn
  have hmaps : Set.MapsTo (c * ·) (Metric.ball (0 : ℂ) r) (Metric.ball 0 r) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt hz
  have hd : DifferentiableOn ℂ (fun z ↦ extendDisc f (c * z)) (ProbabilityTheory.openDisk r) :=
    (differentiableOn_extendDisc f).comp
      (differentiable_const c |>.mul differentiable_id).differentiableOn
      fun z hz ↦ by simpa only [ProbabilityTheory.coe_openDisk] using hmaps hz
  change ProbabilityTheory.taylorCoeff k
      (TauCeti.HolomorphicFunctions.of (ProbabilityTheory.openDisk r) _ hd) = _
  rw [ProbabilityTheory.taylorCoeff_of hr]
  have hid := iteratedDerivWithin_comp_const_smul (𝕜 := ℂ) (F := ℂ) (x := (0 : ℂ))
    (s := Metric.ball (0 : ℂ) r) h0 Metric.isOpen_ball.uniqueDiffOn hfc c hmaps
  rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball (by simpa using h0)] at hid
  rw [hid, mul_zero, smul_eq_mul, ProbabilityTheory.taylorCoeff_def, ← extendDisc_def,
    mul_div_assoc]

/-- Every nonzero `f : HolOpenDisk r` has at least one nonzero Taylor coefficient at `0`. -/
theorem exists_taylorCoeff_ne_zero_of_ne_zero {r : ℝ} {f : HolOpenDisk r} (hf : f ≠ 0) :
    ∃ k : ℕ, ProbabilityTheory.taylorCoeff k f ≠ 0 := by
  by_contra hall; push Not at hall
  have hps : ∀ N : ℕ, ProbabilityTheory.taylorPartialSum N f = 0 := fun N ↦ by
    refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    have he := ProbabilityTheory.extend_taylorPartialSum_of_mem N f
      (show z ∈ ProbabilityTheory.openDisk r from hz)
    simp only [hall, zero_mul, Finset.sum_const_zero] at he
    simpa only [extendDisc_def, extendDisc_zero] using he
  have htend := ProbabilityTheory.tendsto_taylorPartialSum f
  simp_rw [hps] at htend
  exact hf (tendsto_nhds_unique htend tendsto_const_nhds)

/-! ### 4. Closed-disk seminorms, exhaustion seminorms, and Fréchet metrics (Section 1) -/

/-- Compact subset of `ProbabilityTheory.openDisk r` given by `Metric.closedBall 0 s`
(`0 ≤ s < r`). -/
noncomputable def discClosedCompacts {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) :
    TopologicalSpace.Compacts (ProbabilityTheory.openDisk r) :=
  let nc : TopologicalSpace.NonemptyCompacts (ProbabilityTheory.openDisk r) :=
    { carrier := Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) s
      isCompact' := by
        let φ : Metric.closedBall (0 : ℂ) s → ProbabilityTheory.openDisk r :=
          fun z ↦ ⟨z.1, Metric.closedBall_subset_ball hsr z.2⟩
        have hcont : Continuous φ :=
          continuous_subtype_val.subtype_mk fun z ↦ Metric.closedBall_subset_ball hsr z.2
        have : CompactSpace (Metric.closedBall (0 : ℂ) s) :=
          isCompact_iff_compactSpace.mp (isCompact_closedBall 0 s)
        have hrng : Set.range φ = Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) s := by
          ext z; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩⟩
        rw [← hrng]; exact isCompact_range hcont
      nonempty' :=
        ⟨⟨0, Metric.closedBall_subset_ball hsr (Metric.mem_closedBall_self hs0)⟩,
          Metric.mem_closedBall_self hs0⟩ }
  nc.toCompacts

@[simp, grind =]
theorem coe_discClosedCompacts {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) :
    (discClosedCompacts hs0 hsr : Set (ProbabilityTheory.openDisk r)) =
      Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) s := rfl

/-- Supremum seminorm on `HolOpenDisk r` over `Metric.closedBall 0 s` (`0 ≤ s < r`). -/
noncomputable def discSeminorm {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) :
    Seminorm ℂ (HolOpenDisk r) :=
  (ContinuousMap.compactSeminorm ℂ ℂ (discClosedCompacts hs0 hsr)).comp (holSubtypeLM r)

theorem discSeminorm_def {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) :
    discSeminorm hs0 hsr =
      (ContinuousMap.compactSeminorm ℂ ℂ (discClosedCompacts hs0 hsr)).comp (holSubtypeLM r) := rfl

/-- `discSeminorm hs0 hsr f` equals `ProbabilityTheory.supNormClosedBall s f`. -/
theorem discSeminorm_eq_supNormClosedBall {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r)
    (f : HolOpenDisk r) : discSeminorm hs0 hsr f = ProbabilityTheory.supNormClosedBall s f := by
  refine le_antisymm ?_ ?_
  · rw [discSeminorm, Seminorm.comp_apply, holSubtypeLM_apply,
      ContinuousMap.compactSeminorm_le_iff (ProbabilityTheory.supNormClosedBall_nonneg s f)]
    intro z hz
    simpa [extendDisc_apply] using ProbabilityTheory.norm_extend_le_supNormClosedBall hsr f
      (show (z : ℂ) ∈ Metric.closedBall (0 : ℂ) s from hz)
  · rw [ProbabilityTheory.supNormClosedBall_le_iff hs0 hsr]
    intro z hz
    have hz' : (⟨z, Metric.closedBall_subset_ball hsr hz⟩ : ProbabilityTheory.openDisk r) ∈
        discClosedCompacts hs0 hsr := hz
    have hle := ContinuousMap.norm_apply_le_compactSeminorm (𝕜 := ℂ) (holSubtypeLM r f) hz'
    rwa [holSubtypeLM_apply, ← extendDisc_apply f ⟨z, Metric.closedBall_subset_ball hsr hz⟩] at hle

/-- Pointwise norm bound on `Metric.closedBall 0 s` by `discSeminorm hs0 hsr f`. -/
theorem norm_apply_le_discSeminorm {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) (f : HolOpenDisk r)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) s) :
    ‖extendDisc f z‖ ≤ discSeminorm hs0 hsr f := by
  rw [discSeminorm_eq_supNormClosedBall]
  exact ProbabilityTheory.norm_extend_le_supNormClosedBall hsr f hz

/-- Closed-ball characterization of `discSeminorm hs0 hsr`. -/
theorem discSeminorm_le_iff {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) (f : HolOpenDisk r) {M : ℝ} :
    discSeminorm hs0 hsr f ≤ M ↔ ∀ z ∈ Metric.closedBall (0 : ℂ) s, ‖extendDisc f z‖ ≤ M := by
  rw [discSeminorm_eq_supNormClosedBall]
  exact ProbabilityTheory.supNormClosedBall_le_iff hs0 hsr f

/-- Monotonicity of `discSeminorm` in the subdisk radius `s`. -/
theorem discSeminorm_mono {r s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₂ < r) (h₁₂ : s₁ ≤ s₂) :
    discSeminorm hs₁ (h₁₂.trans_lt hs₂) ≤ discSeminorm (hs₁.trans h₁₂) hs₂ := fun f ↦ by
  rw [discSeminorm_le_iff hs₁ (h₁₂.trans_lt hs₂)]
  exact fun _ hz ↦ norm_apply_le_discSeminorm (hs₁.trans h₁₂) hs₂ f
    (Metric.closedBall_subset_closedBall h₁₂ hz)

/-- Submultiplicativity of `discSeminorm` on `HolOpenDisk r`. -/
theorem discSeminorm_mul_le {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) (f g : HolOpenDisk r) :
    discSeminorm hs0 hsr (f * g) ≤ discSeminorm hs0 hsr f * discSeminorm hs0 hsr g := by
  rw [discSeminorm_le_iff hs0 hsr]; intro z hz; rw [extendDisc_mul, norm_mul]
  exact mul_le_mul (norm_apply_le_discSeminorm hs0 hsr f hz)
    (norm_apply_le_discSeminorm hs0 hsr g hz) (norm_nonneg _) (apply_nonneg _ _)

@[simp] theorem discSeminorm_monom {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) (n : ℕ) :
    discSeminorm hs0 hsr (monom r n) = s ^ n := by
  refine le_antisymm ?_ ?_
  · rw [discSeminorm_le_iff hs0 hsr]; intro z hz
    rw [extendDisc_monom n (Metric.closedBall_subset_ball hsr hz), norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) n
  · have hsb : (s : ℂ) ∈ Metric.closedBall (0 : ℂ) s := by
      simp [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hs0]
    have hle := norm_apply_le_discSeminorm hs0 hsr (monom r n) hsb
    simpa [extendDisc_monom n (Metric.closedBall_subset_ball hsr hsb), abs_of_nonneg hs0] using hle

@[simp] theorem discSeminorm_one {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) :
    discSeminorm hs0 hsr (1 : HolOpenDisk r) = 1 := by
  simpa only [monom_zero, pow_zero] using discSeminorm_monom hs0 hsr 0

/-- Every nonzero `f : HolOpenDisk r` (`0 < r`) has positive `discSeminorm` on some
`s ∈ Set.Ioo 0 r`. -/
theorem exists_discSeminorm_pos_of_ne_zero {r : ℝ} (hr : 0 < r) {f : HolOpenDisk r}
    (hf : f ≠ 0) : ∃ (s : ℝ) (hs : s ∈ Set.Ioo 0 r), 0 < discSeminorm hs.1.le hs.2 f := by
  obtain ⟨z, hz, hfz⟩ : ∃ z ∈ Metric.ball (0 : ℂ) r, extendDisc f z ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hf (HolOpenDisk.ext_ball fun z hz ↦ by simp [hzero z hz])
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let s : ℝ := max ‖z‖ (r / 2)
  have hs_mem : s ∈ Set.Ioo 0 r :=
    ⟨lt_of_lt_of_le (half_pos hr) (le_max_right _ _), max_lt hzr (half_lt_self hr)⟩
  have hzs : z ∈ Metric.closedBall (0 : ℂ) s := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left ‖z‖ (r / 2)
  exact ⟨s, hs_mem, (norm_pos_iff.mpr hfz).trans_le
    (norm_apply_le_discSeminorm hs_mem.1.le hs_mem.2 f hzs)⟩

/-- Canonical exhaustion radius `1 - 1 / k` indexed by `k : ℕ+`. -/
noncomputable def discExhaustionRadius (k : ℕ+) : ℝ := 1 - 1 / (k : ℝ)

theorem discExhaustionRadius_def (k : ℕ+) : discExhaustionRadius k = 1 - 1 / (k : ℝ) := rfl

/-- Nonnegativity of `discExhaustionRadius k`. -/
theorem discExhaustionRadius_nonneg (k : ℕ+) : 0 ≤ discExhaustionRadius k := by
  have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
  linarith [div_le_one_of_le₀ hk (by positivity : (0 : ℝ) ≤ k), discExhaustionRadius_def k]

/-- Strict upper bound `discExhaustionRadius k < 1`. -/
theorem discExhaustionRadius_lt_one (k : ℕ+) : discExhaustionRadius k < 1 := by
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
  linarith [one_div_pos.mpr hk, discExhaustionRadius_def k]

/-- Monotonicity of `discExhaustionRadius` in `k : ℕ+`. -/
theorem monotone_discExhaustionRadius : Monotone discExhaustionRadius := fun j k hjk ↦ by
  have hj : (0 : ℝ) < (j : ℝ) := by exact_mod_cast j.pos
  have hle : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  linarith [one_div_le_one_div_of_le hj hle, discExhaustionRadius_def j, discExhaustionRadius_def k]

/-- Convergence `discExhaustionRadius (k.succPNat) → 1` as `k → ∞`. -/
theorem tendsto_discExhaustionRadius :
    Tendsto (fun k : ℕ ↦ discExhaustionRadius k.succPNat) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  rw [sub_zero] at hsub
  exact hsub.congr fun k ↦ by simp [discExhaustionRadius]

/-- The `k`-th exhaustion supremum seminorm `‖·‖_{\infty, 1 - 1/k}` (`k : ℕ+`) on `HolUnitDisc`.
-/
noncomputable def discExhaustionSeminorm (k : ℕ+) : Seminorm ℂ HolUnitDisc :=
  discSeminorm (discExhaustionRadius_nonneg k) (discExhaustionRadius_lt_one k)

theorem discExhaustionSeminorm_def (k : ℕ+) :
    discExhaustionSeminorm k =
      discSeminorm (discExhaustionRadius_nonneg k) (discExhaustionRadius_lt_one k) := rfl

@[simp, grind =]
theorem discExhaustionSeminorm_apply (k : ℕ+) (f : HolUnitDisc) :
    discExhaustionSeminorm k f =
      discSeminorm (discExhaustionRadius_nonneg k) (discExhaustionRadius_lt_one k) f := rfl

/-- At `k = 1`, `discExhaustionSeminorm 1 f` equals `‖extendDisc f 0‖`. -/
theorem discExhaustionSeminorm_one (f : HolUnitDisc) :
    discExhaustionSeminorm 1 f = ‖extendDisc f 0‖ := by
  refine le_antisymm ?_ ?_
  · rw [discExhaustionSeminorm_apply, discSeminorm_le_iff]; intro z hz
    have hz0 : z = 0 := norm_le_zero_iff.mp (by
      simpa [Metric.mem_closedBall, dist_zero_right, discExhaustionRadius] using hz)
    subst hz0; exact le_rfl
  · exact norm_apply_le_discSeminorm _ _ f
      (Metric.mem_closedBall_self (discExhaustionRadius_nonneg 1))

/-- Monotonicity of `discExhaustionSeminorm` in `k : ℕ+`. -/
theorem monotone_discExhaustionSeminorm : Monotone discExhaustionSeminorm :=
  fun _ _ hjk ↦ discSeminorm_mono (discExhaustionRadius_nonneg _)
    (discExhaustionRadius_lt_one _) (monotone_discExhaustionRadius hjk)

private theorem exists_closedBall_discExhaustionRadius_of_isCompact {K : Set ℂ}
    (hK_sub : K ⊆ Metric.ball (0 : ℂ) 1) (hK : IsCompact K) :
    ∃ m : ℕ+, K ⊆ Metric.closedBall (0 : ℂ) (discExhaustionRadius m) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, empty_subset _⟩
  · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hz₀_lt : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz₀K
    obtain ⟨m, hm⟩ := (tendsto_discExhaustionRadius.eventually (lt_mem_nhds hz₀_lt)).exists
    refine ⟨m.succPNat, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hz₀max hz).trans hm.le

/-- `discExhaustionSeminorm : ℕ+ → Seminorm ℂ HolUnitDisc` generates the topology of
`HolUnitDisc`. -/
theorem withSeminorms_discExhaustionSeminorm :
    WithSeminorms (discExhaustionSeminorm : SeminormFamily ℂ HolUnitDisc ℕ+) := by
  have : LocallyCompactSpace (ProbabilityTheory.openDisk 1) :=
    (ProbabilityTheory.openDisk 1).isOpen.locallyCompactSpace
  have hws_sub : WithSeminorms (fun n : ℕ ↦
      (ContinuousMap.exhaustionSeminorm ℂ ℂ (X := ProbabilityTheory.openDisk 1) n).comp
        (holSubtypeLM 1)) :=
    Topology.IsInducing.subtypeVal.withSeminorms (f := holSubtypeLM 1)
      (ContinuousMap.withSeminorms_exhaustionSeminorm ℂ ℂ)
  refine hws_sub.congr ?_ ?_
  · intro k
    obtain ⟨n, hn⟩ := exists_subset_compactCofinalSeq
      (discClosedCompacts (discExhaustionRadius_nonneg k) (discExhaustionRadius_lt_one k)).isCompact
    refine ⟨{n}, 1, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_apply, Finset.sup_singleton, one_smul]
    rw [discExhaustionSeminorm_apply, discSeminorm_def, ContinuousMap.exhaustionSeminorm_def]
    exact ContinuousMap.compactSeminorm_mono (𝕜 := ℂ) (E := ℂ) hn (holSubtypeLM 1 f)
  · intro n
    let K_sub : Set (ProbabilityTheory.openDisk 1) :=
      ContinuousMap.exhaustionCompacts (ProbabilityTheory.openDisk 1) n
    have hKc : IsCompact (Subtype.val '' K_sub) :=
      (ContinuousMap.exhaustionCompacts (ProbabilityTheory.openDisk 1) n).isCompact.image
        continuous_subtype_val
    obtain ⟨m, hm⟩ := exists_closedBall_discExhaustionRadius_of_isCompact
      (by rintro _ ⟨z, -, rfl⟩; exact z.2) hKc
    refine ⟨{m}, 1, fun f ↦ ?_⟩
    have hle : ContinuousMap.exhaustionCompacts (ProbabilityTheory.openDisk 1) n ≤
        discClosedCompacts (discExhaustionRadius_nonneg m) (discExhaustionRadius_lt_one m) :=
      show (ContinuousMap.exhaustionCompacts (ProbabilityTheory.openDisk 1) n :
          Set (ProbabilityTheory.openDisk 1)) ⊆ _ from fun z hz ↦ hm ⟨z, hz, rfl⟩
    simp only [Seminorm.comp_apply, LinearMap.id_apply, Finset.sup_singleton, one_smul]
    rw [discExhaustionSeminorm_apply, discSeminorm_def, ContinuousMap.exhaustionSeminorm_def]
    exact ContinuousMap.compactSeminorm_mono (𝕜 := ℂ) (E := ℂ) hle (holSubtypeLM 1 f)

/-- Continuity criterion on `HolUnitDisc` via `discExhaustionSeminorm` bounds. -/
theorem continuous_of_forall_discExhaustionSeminorm_le (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc)
    (hbdd : ∀ k : ℕ+, ∃ (m : ℕ+) (C : ℝ≥0),
      ∀ f : HolUnitDisc, discExhaustionSeminorm k (T f) ≤ C * discExhaustionSeminorm m f) :
    Continuous T := by
  refine withSeminorms_discExhaustionSeminorm.continuous_of_isBounded
    withSeminorms_discExhaustionSeminorm T fun k ↦ ?_
  obtain ⟨m, C, hm⟩ := hbdd k
  exact ⟨{m}, C, fun f ↦ by simpa [NNReal.smul_def, smul_eq_mul] using hm f⟩

/-- Every linear map preserving every `discExhaustionSeminorm` is continuous. -/
theorem continuous_of_isometry_discExhaustionSeminorm (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc)
    (hiso : ∀ (f : HolUnitDisc) (k : ℕ+),
      discExhaustionSeminorm k (T f) = discExhaustionSeminorm k f) : Continuous T :=
  continuous_of_forall_discExhaustionSeminorm_le T fun k ↦
    ⟨k, 1, fun f ↦ by simpa using (hiso f k).le⟩

/-- Pointwise evaluation `f ↦ extendDisc f z` at `z ∈ Metric.ball 0 1` is continuous. -/
theorem continuous_extendDisc_eval {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun f : HolUnitDisc ↦ extendDisc f z) := by
  let φ : HolUnitDisc →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ extendDisc f z, map_add' := fun f g ↦ extendDisc_add f g z,
      map_smul' := fun c f ↦ extendDisc_smul c f z }
  change Continuous φ
  obtain ⟨m, hm⟩ := exists_closedBall_discExhaustionRadius_of_isCompact
    (Set.singleton_subset_iff.mpr hz) isCompact_singleton
  refine withSeminorms_discExhaustionSeminorm.continuous_normedSpace_rng ℂ φ ⟨{m}, 1, fun f ↦ ?_⟩
  simpa [φ] using norm_apply_le_discSeminorm (discExhaustionRadius_nonneg m)
    (discExhaustionRadius_lt_one m) f (hm rfl)

/-- **First Fréchet Isometry Theorem**: for a monotone
`1`-indexed seminorm family `p₁` over `[RCLike 𝕜]` (in particular on any Fréchet space), `T` is a
`frechetMinDistOne p₁` isometry iff it preserves every `p₁ k`. -/
theorem frechetMinDistOne_isometry_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {p₁ : ℕ+ → Seminorm 𝕜 E} (hp₁ : Monotone p₁) (T : E →ₗ[𝕜] E) :
    (∀ x y : E,
        Seminorm.frechetMinDistOne p₁ (T x) (T y) = Seminorm.frechetMinDistOne p₁ x y) ↔
      ∀ (x : E) (k : ℕ+), p₁ k (T x) = p₁ k x :=
  Seminorm.isometry_frechetMinDistOne_iff hp₁ T

/-- **Second Fréchet Isometry Theorem** (Section 1 quotient-metric lemma): for a monotone
`1`-indexed seminorm family `p₁` over `[RCLike 𝕜]` (in particular on any Fréchet space), `T` is a
`frechetQuotDistOne p₁` isometry iff it preserves every `p₁ k`. -/
theorem frechetQuotDistOne_isometry_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {p₁ : ℕ+ → Seminorm 𝕜 E} (hp₁ : Monotone p₁) (T : E →ₗ[𝕜] E) :
    (∀ x y : E,
        Seminorm.frechetQuotDistOne p₁ (T x) (T y) = Seminorm.frechetQuotDistOne p₁ x y) ↔
      ∀ (x : E) (k : ℕ+), p₁ k (T x) = p₁ k x :=
  Seminorm.isometry_frechetQuotDistOne_iff hp₁ T

/-- Specialization of `frechetMinDistOne_isometry_iff` to `HolUnitDisc`. -/
theorem isometry_holMinDist_iff (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc) :
    (∀ f g : HolUnitDisc,
        Seminorm.frechetMinDistOne discExhaustionSeminorm (T f) (T g) =
          Seminorm.frechetMinDistOne discExhaustionSeminorm f g) ↔
      ∀ (f : HolUnitDisc) (k : ℕ+),
        discExhaustionSeminorm k (T f) = discExhaustionSeminorm k f :=
  frechetMinDistOne_isometry_iff monotone_discExhaustionSeminorm T

/-- Specialization of `frechetQuotDistOne_isometry_iff` to `HolUnitDisc`. -/
theorem isometry_holQuotDist_iff (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc) :
    (∀ f g : HolUnitDisc,
        Seminorm.frechetQuotDistOne discExhaustionSeminorm (T f) (T g) =
          Seminorm.frechetQuotDistOne discExhaustionSeminorm f g) ↔
      ∀ (f : HolUnitDisc) (k : ℕ+),
        discExhaustionSeminorm k (T f) = discExhaustionSeminorm k f :=
  frechetQuotDistOne_isometry_iff monotone_discExhaustionSeminorm T

/-- Every `ℂ`-linear isometry for `frechetMinDistOne discExhaustionSeminorm` is continuous. -/
theorem continuous_of_frechetMinDistOne_isometry (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc)
    (hiso : ∀ f g : HolUnitDisc,
      Seminorm.frechetMinDistOne discExhaustionSeminorm (T f) (T g) =
        Seminorm.frechetMinDistOne discExhaustionSeminorm f g) : Continuous T :=
  continuous_of_isometry_discExhaustionSeminorm T ((isometry_holMinDist_iff T).mp hiso)

/-- Every `ℂ`-linear isometry for `frechetQuotDistOne discExhaustionSeminorm` is continuous. -/
theorem continuous_of_frechetQuotDistOne_isometry (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc)
    (hiso : ∀ f g : HolUnitDisc,
      Seminorm.frechetQuotDistOne discExhaustionSeminorm (T f) (T g) =
        Seminorm.frechetQuotDistOne discExhaustionSeminorm f g) : Continuous T :=
  continuous_of_isometry_discExhaustionSeminorm T ((isometry_holQuotDist_iff T).mp hiso)

/-! ### 5. Standard operators on `HolUnitDisc` (Sections 1 & 3) -/

/-- Composition operator `C_φ(f) = f ∘ φ` on `HolUnitDisc`. -/
noncomputable def compOp (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    HolUnitDisc →L[ℂ] HolUnitDisc :=
  let toLM : HolUnitDisc →ₗ[ℂ] HolUnitDisc :=
    { toFun := fun f ↦ ofDisc (fun z ↦ extendDisc f (extendDisc φ z))
        ((differentiableOn_extendDisc f).comp (differentiableOn_extendDisc φ) hmaps)
      map_add' := fun f g ↦ HolOpenDisk.ext_ball fun z hz ↦ by
        rw [extendDisc_add, extendDisc_ofDisc_of_mem _ _ hz, extendDisc_ofDisc_of_mem _ _ hz,
          extendDisc_ofDisc_of_mem _ _ hz, extendDisc_add]
      map_smul' := fun c f ↦ HolOpenDisk.ext_ball fun z hz ↦ by
        rw [RingHom.id_apply, extendDisc_smul, extendDisc_ofDisc_of_mem _ _ hz,
          extendDisc_ofDisc_of_mem _ _ hz, extendDisc_smul] }
  { toLinearMap := toLM
    cont := continuous_of_forall_discExhaustionSeminorm_le toLM fun k ↦ by
      let K := (extendDisc φ) '' Metric.closedBall (0 : ℂ) (discExhaustionRadius k)
      have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 := by
        rintro _ ⟨z, hz, rfl⟩
        exact hmaps (Metric.closedBall_subset_ball (discExhaustionRadius_lt_one k) hz)
      have hKc : IsCompact K :=
        (isCompact_closedBall (0 : ℂ) (discExhaustionRadius k)).image_of_continuousOn
          ((differentiableOn_extendDisc φ).continuousOn.mono
            (Metric.closedBall_subset_ball (discExhaustionRadius_lt_one k)))
      obtain ⟨m, hm⟩ := exists_closedBall_discExhaustionRadius_of_isCompact hK_sub hKc
      refine ⟨m, 1, fun f ↦ ?_⟩
      rw [NNReal.coe_one, one_mul, discExhaustionSeminorm_apply, discSeminorm_le_iff]
      intro z hz
      have hzb := Metric.closedBall_subset_ball (discExhaustionRadius_lt_one k) hz
      have hval : extendDisc (toLM f) z = extendDisc f (extendDisc φ z) :=
        extendDisc_ofDisc_of_mem _ _ hzb
      rw [hval]
      exact norm_apply_le_discSeminorm (discExhaustionRadius_nonneg m)
        (discExhaustionRadius_lt_one m) f (hm ⟨z, hz, rfl⟩) }

theorem compOp_def (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (f : HolUnitDisc) :
    compOp φ hmaps f = ofDisc (fun z ↦ extendDisc f (extendDisc φ z))
      ((differentiableOn_extendDisc f).comp (differentiableOn_extendDisc φ) hmaps) := rfl

@[simp, grind =]
theorem compOp_apply (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (f : HolUnitDisc) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extendDisc (compOp φ hmaps f) z = extendDisc f (extendDisc φ z) := by
  rw [compOp_def, extendDisc_ofDisc_of_mem _ _ hz]

@[simp] theorem compOp_one (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    compOp φ hmaps 1 = 1 := HolOpenDisk.ext_ball fun z hz ↦ by simp [hz, hmaps hz]

/-- `compOp` preserves products in `HolUnitDisc`. -/
theorem compOp_mul (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (f g : HolUnitDisc) : compOp φ hmaps (f * g) = compOp φ hmaps f * compOp φ hmaps g :=
  HolOpenDisk.ext_ball fun z hz ↦ by simp [hz]

/-- Self-map witness for `monom 1 1` on `Metric.ball 0 1`. -/
theorem mapsTo_monom_one :
    Set.MapsTo (extendDisc (monom 1 1)) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
  fun _ hz ↦ by simp [hz]

@[simp] theorem compOp_id
    (hmaps : Set.MapsTo (extendDisc (monom 1 1)) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    compOp (monom 1 1) hmaps = ContinuousLinearMap.id ℂ HolUnitDisc :=
  ContinuousLinearMap.ext fun _ ↦ HolOpenDisk.ext_ball fun z hz ↦ by simp [hz]

/-- Composition of two composition operators is a composition operator. -/
theorem compOp_comp (φ₁ φ₂ : HolUnitDisc)
    (h₁ : Set.MapsTo (extendDisc φ₁) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (h₂ : Set.MapsTo (extendDisc φ₂) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    let hmaps : Set.MapsTo (extendDisc (compOp φ₁ h₁ φ₂)) (Metric.ball (0 : ℂ) 1)
        (Metric.ball 0 1) := fun z hz ↦ by rw [compOp_apply φ₁ h₁ φ₂ hz]; exact h₂ (h₁ hz)
    (compOp φ₁ h₁).comp (compOp φ₂ h₂) = compOp (compOp φ₁ h₁ φ₂) hmaps := by
  intro hmaps; ext1 f; refine HolOpenDisk.ext_ball fun z hz ↦ ?_
  rw [ContinuousLinearMap.comp_apply, compOp_apply _ _ _ hz, compOp_apply _ _ _ (h₁ hz),
    compOp_apply _ hmaps _ hz, compOp_apply _ _ _ hz]

/-- Powers of a composition operator act by iterates of the symbol. -/
theorem compOp_pow (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (n : ℕ) (f : HolUnitDisc) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extendDisc (((compOp φ hmaps) ^ n) f) z = extendDisc f ((extendDisc φ)^[n] z) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Function.iterate_succ_apply']
    exact (ih (compOp φ hmaps f)).trans (compOp_apply φ hmaps f (hmaps.iterate n hz))

/-- Multiplication operator `M_m(f) = m * f` on `HolUnitDisc`. -/
noncomputable def mulOp (m : HolUnitDisc) : HolUnitDisc →L[ℂ] HolUnitDisc :=
  let toLM : HolUnitDisc →ₗ[ℂ] HolUnitDisc :=
    { toFun := fun f ↦ m * f, map_add' := fun f g ↦ mul_add m f g,
      map_smul' := fun c f ↦ mul_smul_comm c m f }
  { toLinearMap := toLM
    cont := continuous_of_forall_discExhaustionSeminorm_le toLM fun k ↦
      ⟨k, ⟨discExhaustionSeminorm k m, apply_nonneg _ _⟩, fun f ↦
        discSeminorm_mul_le (discExhaustionRadius_nonneg k) (discExhaustionRadius_lt_one k) m f⟩ }

theorem mulOp_def (m f : HolUnitDisc) : mulOp m f = m * f := rfl

@[simp, grind =] theorem mulOp_apply (m f : HolUnitDisc) : mulOp m f = m * f := rfl

@[simp] theorem mulOp_one : mulOp (1 : HolUnitDisc) = ContinuousLinearMap.id ℂ HolUnitDisc := by
  ext1 f; simp

@[simp] theorem mulOp_mul (m₁ m₂ : HolUnitDisc) :
    mulOp (m₁ * m₂) = (mulOp m₁).comp (mulOp m₂) := by ext1 f; simp [mul_assoc]

@[simp] theorem mulOp_pow (m : HolUnitDisc) (n : ℕ) : (mulOp m) ^ n = mulOp (m ^ n) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih => rw [pow_succ', ih, ContinuousLinearMap.mul_def, ← mulOp_mul, pow_succ']

/-- `mulOp m` is a unit iff `m` is zero-free on `Metric.ball 0 1`. -/
theorem isUnit_mulOp_iff (m : HolUnitDisc) :
    IsUnit (mulOp m) ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, extendDisc m z ≠ 0 := by
  constructor
  · intro hu z hz hmz
    obtain ⟨g, hg⟩ := ((isUnit_iff_bijective (mulOp m)).mp hu).2 1
    have hmul : extendDisc (m * g) z = extendDisc (1 : HolUnitDisc) z :=
      congrArg (fun h ↦ extendDisc h z) hg
    rw [extendDisc_mul, extendDisc_one hz, hmz, zero_mul] at hmul; exact zero_ne_one hmul
  · intro hm0
    let mInv : HolUnitDisc := ofDisc (fun z ↦ (extendDisc m z)⁻¹)
      ((differentiableOn_extendDisc m).inv hm0)
    have hinv1 : m * mInv = 1 := HolOpenDisk.ext_ball fun z hz ↦ by
      rw [extendDisc_mul, extendDisc_ofDisc_of_mem _ _ hz, extendDisc_one hz,
        mul_inv_cancel₀ (hm0 z hz)]
    have hinv2 : mInv * m = 1 := mul_comm m mInv ▸ hinv1
    refine ⟨⟨mulOp m, mulOp mInv, ?_, ?_⟩, rfl⟩
    · rw [ContinuousLinearMap.mul_def, ← mulOp_mul, hinv1, mulOp_one, ContinuousLinearMap.one_def]
    · rw [ContinuousLinearMap.mul_def, ← mulOp_mul, hinv2, mulOp_one, ContinuousLinearMap.one_def]

/-- Weighted composition operator `W_{m, φ}(f) = m * (f ∘ φ)` on `HolUnitDisc`. -/
noncomputable def weightedCompOp (m φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    HolUnitDisc →L[ℂ] HolUnitDisc := (mulOp m).comp (compOp φ hmaps)

theorem weightedCompOp_def (m φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    weightedCompOp m φ hmaps = (mulOp m).comp (compOp φ hmaps) := rfl

/-- Factorization `W_{m, φ} = M_m ∘ C_φ`. -/
theorem weightedCompOp_eq_mulOp_comp (m φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    weightedCompOp m φ hmaps = (mulOp m).comp (compOp φ hmaps) := rfl

@[simp, grind =] theorem weightedCompOp_apply (m φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (f : HolUnitDisc) (z : ℂ) :
    extendDisc (weightedCompOp m φ hmaps f) z = extendDisc m z * extendDisc f (extendDisc φ z) := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [weightedCompOp, hz]

@[simp] theorem weightedCompOp_one (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    weightedCompOp 1 φ hmaps = compOp φ hmaps := by simp [weightedCompOp]

@[simp] theorem weightedCompOp_id (m : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc (monom 1 1)) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    weightedCompOp m (monom 1 1) hmaps = mulOp m := by simp [weightedCompOp]

/-- Iterates of a weighted composition operator on `Metric.ball 0 1`. -/
theorem weightedCompOp_pow_apply (m φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (n : ℕ) (f : HolUnitDisc) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extendDisc (((weightedCompOp m φ hmaps) ^ n) f) z =
      (∏ j ∈ Finset.range n, extendDisc m ((extendDisc φ)^[j] z)) *
        extendDisc f ((extendDisc φ)^[n] z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      weightedCompOp_apply, ih (hmaps hz), Finset.prod_range_succ', Function.iterate_zero_apply]
    simp_rw [Function.iterate_succ_apply]; ring

/-- Self-map witness for the disk rotation `z ↦ (β : ℂ) * z` (`β : Circle`). -/
theorem mapsTo_rot (β : Circle) :
    Set.MapsTo (extendDisc ((β : ℂ) • monom 1 1)) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
  fun z hz ↦ by
    rw [extendDisc_smul, extendDisc_monom 1 hz, pow_one]
    simpa [Metric.mem_ball, dist_zero_right] using hz

/-- Canonical isometric weighted composition operator `T_{α, β}(f)(z) = α * f(β * z)`. -/
noncomputable def rotIsoOp (α β : Circle) : HolUnitDisc →L[ℂ] HolUnitDisc :=
  weightedCompOp ((α : ℂ) • (1 : HolUnitDisc)) ((β : ℂ) • monom 1 1) (mapsTo_rot β)

theorem rotIsoOp_def (α β : Circle) :
    rotIsoOp α β =
      weightedCompOp ((α : ℂ) • (1 : HolUnitDisc)) ((β : ℂ) • monom 1 1) (mapsTo_rot β) := rfl

/-- Realization of `rotIsoOp α β` as a `weightedCompOp` for any proof of `MapsTo`. -/
theorem rotIsoOp_eq_weightedCompOp (α β : Circle)
    (hmaps : Set.MapsTo (extendDisc ((β : ℂ) • monom 1 1))
      (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    rotIsoOp α β = weightedCompOp ((α : ℂ) • (1 : HolUnitDisc)) ((β : ℂ) • monom 1 1) hmaps := rfl

@[simp, grind =] theorem rotIsoOp_apply (α β : Circle) (f : HolUnitDisc) (z : ℂ) :
    extendDisc (rotIsoOp α β f) z = (α : ℂ) * extendDisc f ((β : ℂ) * z) := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · simp [rotIsoOp, hz]
  · have hbz : (β : ℂ) * z ∉ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    simp [rotIsoOp, hz, hbz]

@[simp] theorem rotIsoOp_one_one : rotIsoOp 1 1 = ContinuousLinearMap.id ℂ HolUnitDisc :=
  ContinuousLinearMap.ext fun _ ↦ HolOpenDisk.ext_ball fun _ _ ↦ by simp

@[simp] theorem rotIsoOp_mul (α₁ β₁ α₂ β₂ : Circle) :
    (rotIsoOp α₁ β₁).comp (rotIsoOp α₂ β₂) = rotIsoOp (α₁ * α₂) (β₁ * β₂) := by
  ext1 f; refine HolOpenDisk.ext_ball fun z _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, rotIsoOp_apply, Circle.coe_mul]
  rw [← mul_assoc (α₁ : ℂ), mul_comm (β₁ : ℂ) (β₂ : ℂ), mul_assoc (β₂ : ℂ)]

/-- Every `rotIsoOp α β` is invertible with inverse `rotIsoOp α⁻¹ β⁻¹`. -/
theorem rotIsoOp_isUnit (α β : Circle) : IsUnit (rotIsoOp α β) := by
  refine ⟨⟨rotIsoOp α β, rotIsoOp α⁻¹ β⁻¹, ?_, ?_⟩, rfl⟩
  · rw [ContinuousLinearMap.mul_def, rotIsoOp_mul, mul_inv_cancel, mul_inv_cancel, rotIsoOp_one_one]
    rfl
  · rw [ContinuousLinearMap.mul_def, rotIsoOp_mul, inv_mul_cancel, inv_mul_cancel, rotIsoOp_one_one]
    rfl

@[simp] theorem rotIsoOp_pow (α β : Circle) (n : ℕ) :
    (rotIsoOp α β) ^ n = rotIsoOp (α ^ n) (β ^ n) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ', ih, ContinuousLinearMap.mul_def, rotIsoOp_mul, ← pow_succ', ← pow_succ']

/-- `rotIsoOp α β` preserves every closed-disk supremum seminorm `discSeminorm hs0 hs1`. -/
theorem discSeminorm_rotIsoOp {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (α β : Circle)
    (f : HolUnitDisc) : discSeminorm hs0 hs1 (rotIsoOp α β f) = discSeminorm hs0 hs1 f := by
  refine le_antisymm ?_ ?_
  · rw [discSeminorm_le_iff hs0 hs1]; intro z hz
    rw [rotIsoOp_apply, norm_mul, Circle.norm_coe, one_mul]
    exact norm_apply_le_discSeminorm hs0 hs1 f
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  · rw [discSeminorm_le_iff hs0 hs1]; intro z hz
    have hbz : (β⁻¹ : ℂ) * z ∈ Metric.closedBall (0 : ℂ) s := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hle := norm_apply_le_discSeminorm hs0 hs1 (rotIsoOp α β f) hbz
    rw [rotIsoOp_apply, norm_mul, Circle.norm_coe, one_mul, ← mul_assoc, ← Circle.coe_inv,
      ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul] at hle
    exact hle

/-- `rotIsoOp α β` preserves every exhaustion seminorm `discExhaustionSeminorm k`. -/
theorem discExhaustionSeminorm_rotIsoOp (k : ℕ+) (α β : Circle) (f : HolUnitDisc) :
    discExhaustionSeminorm k (rotIsoOp α β f) = discExhaustionSeminorm k f :=
  discSeminorm_rotIsoOp (discExhaustionRadius_nonneg k) (discExhaustionRadius_lt_one k) α β f

/-- `rotIsoOp α β` is an isometry for `frechetMinDistOne discExhaustionSeminorm`. -/
theorem frechetMinDistOne_rotIsoOp (α β : Circle) (f g : HolUnitDisc) :
    Seminorm.frechetMinDistOne discExhaustionSeminorm (rotIsoOp α β f) (rotIsoOp α β g) =
      Seminorm.frechetMinDistOne discExhaustionSeminorm f g :=
  (isometry_holMinDist_iff (rotIsoOp α β).toLinearMap).mpr
    (fun h k ↦ discExhaustionSeminorm_rotIsoOp k α β h) f g

/-- `rotIsoOp α β` is an isometry for `frechetQuotDistOne discExhaustionSeminorm`. -/
theorem frechetQuotDistOne_rotIsoOp (α β : Circle) (f g : HolUnitDisc) :
    Seminorm.frechetQuotDistOne discExhaustionSeminorm (rotIsoOp α β f) (rotIsoOp α β g) =
      Seminorm.frechetQuotDistOne discExhaustionSeminorm f g :=
  (isometry_holQuotDist_iff (rotIsoOp α β).toLinearMap).mpr
    (fun h k ↦ discExhaustionSeminorm_rotIsoOp k α β h) f g

/-! ### 6. Isometries, similarity, point spectrum, periodicity, and `Lemme - ACC` -/

/-- A continuous `ℂ`-linear operator on `HolUnitDisc` is a Fréchet isometry if it preserves every
`discExhaustionSeminorm k`. -/
def IsHolIsometry (T : HolUnitDisc →L[ℂ] HolUnitDisc) : Prop :=
  ∀ (f : HolUnitDisc) (k : ℕ+), discExhaustionSeminorm k (T f) = discExhaustionSeminorm k f

theorem isHolIsometry_def (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    IsHolIsometry T =
      (∀ (f : HolUnitDisc) (k : ℕ+), discExhaustionSeminorm k (T f) = discExhaustionSeminorm k f) :=
  rfl

@[simp, grind =] theorem isHolIsometry_iff (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    IsHolIsometry T ↔
      ∀ (f : HolUnitDisc) (k : ℕ+), discExhaustionSeminorm k (T f) = discExhaustionSeminorm k f :=
  Iff.rfl

/-- Equivalence between `IsHolIsometry` and metric isometry for `frechetMinDistOne`. -/
theorem isHolIsometry_iff_frechetMinDistOne (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    IsHolIsometry T ↔
      ∀ f g : HolUnitDisc,
        Seminorm.frechetMinDistOne discExhaustionSeminorm (T f) (T g) =
          Seminorm.frechetMinDistOne discExhaustionSeminorm f g :=
  (isometry_holMinDist_iff T.toLinearMap).symm

/-- Equivalence between `IsHolIsometry` and metric isometry for `frechetQuotDistOne`. -/
theorem isHolIsometry_iff_frechetQuotDistOne (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    IsHolIsometry T ↔
      ∀ f g : HolUnitDisc,
        Seminorm.frechetQuotDistOne discExhaustionSeminorm (T f) (T g) =
          Seminorm.frechetQuotDistOne discExhaustionSeminorm f g :=
  (isometry_holQuotDist_iff T.toLinearMap).symm

/-- Every `rotIsoOp α β` is a Fréchet isometry. -/
theorem IsHolIsometry.rotIsoOp (α β : Circle) : IsHolIsometry (rotIsoOp α β) :=
  fun f k ↦ discExhaustionSeminorm_rotIsoOp k α β f

/-- The identity operator on `HolUnitDisc` is a Fréchet isometry. -/
theorem IsHolIsometry.id : IsHolIsometry (ContinuousLinearMap.id ℂ HolUnitDisc) := fun _ _ ↦ rfl

/-- Composition of two Fréchet isometries is a Fréchet isometry. -/
theorem IsHolIsometry.comp {T S : HolUnitDisc →L[ℂ] HolUnitDisc}
    (hT : IsHolIsometry T) (hS : IsHolIsometry S) : IsHolIsometry (T.comp S) :=
  fun f k ↦ (hT (S f) k).trans (hS f k)

/-- Powers of a Fréchet isometry are Fréchet isometries. -/
theorem IsHolIsometry.pow {T : HolUnitDisc →L[ℂ] HolUnitDisc} (hT : IsHolIsometry T) (n : ℕ) :
    IsHolIsometry (T ^ n) := by
  induction n with
  | zero => exact IsHolIsometry.id
  | succ n ih => rw [pow_succ, ContinuousLinearMap.mul_def]; exact ih.comp hT

private lemma clm_unit_mul_inv (U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ) (f : HolUnitDisc) :
    (U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
      ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) f) = f :=
  congrArg (fun (L : HolUnitDisc →L[ℂ] HolUnitDisc) ↦ L f) U.mul_inv

/-- Two operators `T, V : HolUnitDisc →L[ℂ] HolUnitDisc` are *similar*
if `∃ U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ, U⁻¹ ∘ T ∘ U = V`. -/
def AreSimilar (T V : HolUnitDisc →L[ℂ] HolUnitDisc) : Prop :=
  ∃ U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ,
    (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (T.comp U.val) = V

theorem areSimilar_def (T V : HolUnitDisc →L[ℂ] HolUnitDisc) :
    AreSimilar T V =
      (∃ U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ,
        (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (T.comp U.val) = V) := rfl

@[grind =] theorem areSimilar_iff (T V : HolUnitDisc →L[ℂ] HolUnitDisc) :
    AreSimilar T V ↔
      ∃ U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ,
        (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (T.comp U.val) = V := Iff.rfl

/-- Similarity is reflexive. -/
theorem AreSimilar.refl (T : HolUnitDisc →L[ℂ] HolUnitDisc) : AreSimilar T T := ⟨1, by ext1 f; rfl⟩

/-- Similarity is symmetric. -/
theorem AreSimilar.symm {T V : HolUnitDisc →L[ℂ] HolUnitDisc} (h : AreSimilar T V) :
    AreSimilar V T := by
  obtain ⟨U, rfl⟩ := h; refine ⟨U⁻¹, ?_⟩; ext1 f
  change (U.val : HolUnitDisc →L[ℂ] HolUnitDisc) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)
    (T ((U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
      ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) f)))) = T f
  rw [clm_unit_mul_inv U, clm_unit_mul_inv U]

/-- Similarity is transitive. -/
theorem AreSimilar.trans {T V W : HolUnitDisc →L[ℂ] HolUnitDisc}
    (h₁ : AreSimilar T V) (h₂ : AreSimilar V W) : AreSimilar T W := by
  obtain ⟨U₁, rfl⟩ := h₁; obtain ⟨U₂, rfl⟩ := h₂; refine ⟨U₁ * U₂, ?_⟩; ext1 f
  have hinv : (↑(U₁ * U₂)⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) =
      (↑U₂⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (↑U₁⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) := by
    rw [mul_inv_rev]; rfl
  have hval : (U₁ * U₂).val = U₁.val.comp U₂.val := rfl
  simp only [ContinuousLinearMap.comp_apply]
  rw [hinv, hval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- Similarity is preserved by operator powers. -/
theorem AreSimilar.pow {T V : HolUnitDisc →L[ℂ] HolUnitDisc} (h : AreSimilar T V) (n : ℕ) :
    AreSimilar (T ^ n) (V ^ n) := by
  obtain ⟨U, hU⟩ := h; refine ⟨U, ?_⟩
  have hmul : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val = V := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    exact hU
  have hpow : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ n * U.val = V ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]; exact U.inv_mul
    | succ n ih =>
      have hmid : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (T ^ n * T) * U.val =
          ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ n * U.val) *
            ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val) := by
        calc (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (T ^ n * T) * U.val
            = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ n *
                ((U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) * (T * U.val)) := by
              rw [U.mul_inv, one_mul]; simp only [mul_assoc]
          _ = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ n * U.val) *
                ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val) := by simp only [mul_assoc]
      rw [pow_succ, hmid, ih, hmul, ← pow_succ]
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc]; exact hpow

/-- Similar operators are simultaneously units. -/
theorem AreSimilar.isUnit_iff {T V : HolUnitDisc →L[ℂ] HolUnitDisc} (h : AreSimilar T V) :
    IsUnit T ↔ IsUnit V := by
  obtain ⟨U, rfl⟩ := h
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc]
  refine ⟨fun hT ↦ ((U⁻¹).isUnit.mul hT).mul U.isUnit, fun hV ↦ ?_⟩
  have heq : U.val * ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val) *
      (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) = T := by
    calc U.val * ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val) *
          (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)
        = (U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) * T *
            (U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) := by simp only [mul_assoc]
      _ = T := by rw [U.mul_inv, one_mul, mul_one]
  exact heq ▸ (U.isUnit.mul hV).mul (U⁻¹).isUnit

/-- The point spectrum $\sigma_p(T)$ of `T : HolUnitDisc →L[ℂ] HolUnitDisc`. -/
def pointSpectrum (T : HolUnitDisc →L[ℂ] HolUnitDisc) : Set ℂ :=
  {μ : ℂ | ∃ f : HolUnitDisc, f ≠ 0 ∧ T f = μ • f}

theorem pointSpectrum_def (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    pointSpectrum T = {μ : ℂ | ∃ f : HolUnitDisc, f ≠ 0 ∧ T f = μ • f} := rfl

@[simp, grind =] theorem mem_pointSpectrum_iff {T : HolUnitDisc →L[ℂ] HolUnitDisc} {μ : ℂ} :
    μ ∈ pointSpectrum T ↔ ∃ f : HolUnitDisc, f ≠ 0 ∧ T f = μ • f := Iff.rfl

/-- Every eigenvalue of `T : HolUnitDisc →L[ℂ] HolUnitDisc` lies in `spectrum ℂ T`. -/
theorem pointSpectrum_subset_spectrum (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    pointSpectrum T ⊆ spectrum ℂ T := by
  rintro μ ⟨f, hf0, hTf⟩
  rw [spectrum.mem_iff, isUnit_iff_bijective]
  intro hbij
  have hzero : (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) f = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, hTf]
  exact hf0 (hbij.injective (hzero.trans (map_zero _).symm))

/-- Similar operators have the same point spectrum. -/
theorem AreSimilar.pointSpectrum_eq {T V : HolUnitDisc →L[ℂ] HolUnitDisc}
    (h : AreSimilar T V) : pointSpectrum T = pointSpectrum V := by
  ext μ
  suffices hsub : ∀ {A B : HolUnitDisc →L[ℂ] HolUnitDisc},
      AreSimilar A B → μ ∈ pointSpectrum A → μ ∈ pointSpectrum B from ⟨hsub h, hsub h.symm⟩
  rintro A B ⟨U, rfl⟩ ⟨f, hf0, hAf⟩
  refine ⟨(↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) f, fun h0 ↦ hf0 ?_, ?_⟩
  · have h1 := congrArg (fun g ↦ (U.val : HolUnitDisc →L[ℂ] HolUnitDisc) g) h0
    rwa [clm_unit_mul_inv U, map_zero] at h1
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      clm_unit_mul_inv U, hAf, map_smul]

/-- Similar operators have the same spectrum. -/
theorem AreSimilar.spectrum_eq {T V : HolUnitDisc →L[ℂ] HolUnitDisc} (h : AreSimilar T V) :
    spectrum ℂ T = spectrum ℂ V := by
  obtain ⟨U, rfl⟩ := h; ext μ; simp only [spectrum.mem_iff]
  have h1 : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * 1 * U.val = 1 := by rw [mul_one, U.inv_mul]
  have hconj : algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ -
      (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (T.comp U.val) =
      (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
        (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) * U.val := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc]
  rw [hconj]
  refine not_congr ⟨fun hT ↦ ((U⁻¹).isUnit.mul hT).mul U.isUnit, fun hV ↦ ?_⟩
  have heq : U.val * ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
      (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) * U.val) *
      (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) =
      algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T := by
    calc U.val * ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
          (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) * U.val) *
          (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)
        = (U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) *
            (algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T) *
            (U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) := by simp only [mul_assoc]
      _ = algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - T := by rw [U.mul_inv, one_mul, mul_one]
  exact heq ▸ (U.isUnit.mul hV).mul (U⁻¹).isUnit

/-- A circle rotation `β : Circle` is *periodic* if
`∃ N : ℕ, 0 < N ∧ β ^ N = 1`. -/
def IsPeriodicRotation (β : Circle) : Prop := ∃ N : ℕ, 0 < N ∧ β ^ N = 1

theorem isPeriodicRotation_def (β : Circle) :
    IsPeriodicRotation β = (∃ N : ℕ, 0 < N ∧ β ^ N = 1) := rfl

@[simp, grind =] theorem isPeriodicRotation_iff (β : Circle) :
    IsPeriodicRotation β ↔ ∃ N : ℕ, 0 < N ∧ β ^ N = 1 := Iff.rfl

/-- A circle rotation `β : Circle` is *aperiodic* if
`∀ n : ℕ, 0 < n → β ^ n ≠ 1`. -/
def IsAperiodicRotation (β : Circle) : Prop := ∀ n : ℕ, 0 < n → β ^ n ≠ 1

theorem isAperiodicRotation_def (β : Circle) :
    IsAperiodicRotation β = (∀ n : ℕ, 0 < n → β ^ n ≠ 1) := rfl

@[simp, grind =] theorem isAperiodicRotation_iff (β : Circle) :
    IsAperiodicRotation β ↔ ∀ n : ℕ, 0 < n → β ^ n ≠ 1 := Iff.rfl

/-- A rotation is not periodic if and only if it is aperiodic. -/
theorem not_isPeriodicRotation_iff_isAperiodicRotation (β : Circle) :
    ¬ IsPeriodicRotation β ↔ IsAperiodicRotation β := by
  simp [IsPeriodicRotation, IsAperiodicRotation]

/-- A rotation is not aperiodic if and only if it is periodic. -/
theorem not_isAperiodicRotation_iff_isPeriodicRotation (β : Circle) :
    ¬ IsAperiodicRotation β ↔ IsPeriodicRotation β := by
  simp [IsPeriodicRotation, IsAperiodicRotation]

/-- `β : Circle` is aperiodic iff its preimage in `AddCircle (1 : ℝ)` has `addOrderOf = 0`. -/
theorem isAperiodicRotation_iff_addOrderOf_eq_zero (β : Circle) :
    IsAperiodicRotation β ↔
      addOrderOf ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm β) = 0 := by
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let a : AddCircle (1 : ℝ) := e.symm β
  have ha_to : AddCircle.toCircle a = β := by
    have ha : e a = β := e.apply_symm_apply β
    simpa [e, AddCircle.homeomorphCircle_apply] using ha
  have hpow : ∀ n : ℕ, β ^ n = 1 ↔ n • a = 0 := fun n ↦ by
    rw [← ha_to, ← AddCircle.toCircle_nsmul, ← AddCircle.toCircle_zero,
      (AddCircle.injective_toCircle one_ne_zero).eq_iff]
  constructor
  · intro haper; rw [addOrderOf_eq_zero_iff]; intro hfin
    obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    exact haper n hn ((hpow n).mpr hna)
  · intro hord n hn hbn; rw [hpow n] at hbn
    exact addOrderOf_eq_zero_iff.mp hord (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hbn⟩)

/-- `Circle.exp (2 * π * ξ)` is aperiodic iff `ξ` is irrational, bridging `Circle` with
`UnitAddTorus.IsNonResonantModZ` and `AddCircle.UniqueErgodicity`. -/
theorem isAperiodicRotation_exp_iff (ξ : ℝ) :
    IsAperiodicRotation (Circle.exp (2 * Real.pi * ξ)) ↔ Irrational ξ := by
  have heq : Circle.exp (2 * Real.pi * ξ) =
      AddCircle.homeomorphCircle (T := 1) one_ne_zero (ξ : AddCircle (1 : ℝ)) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rw [heq, isAperiodicRotation_iff_addOrderOf_eq_zero, Homeomorph.symm_apply_apply,
    ← AddCircle.denseRange_zsmul_iff (p := 1), AddCircle.denseRange_zsmul_coe_iff, div_one]

/-- Every aperiodic rotation `β : Circle` has infinite forward orbit `{β ^ n | n : ℕ}`. -/
theorem infinite_range_pow_of_isAperiodicRotation {β : Circle} (hβ : IsAperiodicRotation β) :
    (Set.range (fun n : ℕ ↦ β ^ n)).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ β ^ n) := by
    intro m n hmn
    wlog hle : m ≤ n
    · exact (this hβ hmn.symm (le_of_not_ge hle)).symm
    have hdiff : β ^ (n - m) = 1 := by
      rw [← mul_right_inj (β ^ m), ← pow_add, add_comm m (n - m), Nat.sub_add_cancel hle, mul_one]
      exact hmn.symm
    by_contra hne; exact hβ (n - m) (Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)) hdiff
  exact Set.infinite_range_of_injective hinj

/-- **ACC composition operator characterization**: `T` is a composition
operator iff `T (monom 1 n) = (T (monom 1 1)) ^ n` for all `n : ℕ`. -/
theorem isCompOp_iff_map_monom (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    (∃ (φ : HolUnitDisc)
        (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)),
        T = compOp φ hmaps) ↔
      ∀ n : ℕ, T (monom 1 n) = (T (monom 1 1)) ^ n := by
  constructor
  · rintro ⟨φ, hmaps, rfl⟩ n
    refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    rw [compOp_apply φ hmaps (monom 1 n) hz, extendDisc_monom n (hmaps hz),
      extendDisc_pow _ n hz, compOp_apply φ hmaps (monom 1 1) hz,
      extendDisc_monom 1 (hmaps hz), pow_one]
  · intro hmon
    let φ : HolUnitDisc := T (monom 1 1)
    have hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) := by
      intro z₀ hz₀; by_contra hnot
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
      have hφ0 : extendDisc φ z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnot; linarith
      let c : ℂ := (extendDisc φ z₀)⁻¹
      have hc : ‖c‖ ≤ 1 := by simpa [c, norm_inv] using inv_le_one_of_one_le₀ hnot
      have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - c * z ≠ 0 := fun z hz heq ↦ by
        have h1 : ‖c * z‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
        have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have h2 : ‖c * z‖ < 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt hzn
        linarith
      let g : HolUnitDisc := ofDisc (fun z ↦ (1 - c * z)⁻¹)
        ((differentiable_const (1 : ℂ) |>.sub
          (differentiable_const c |>.mul differentiable_id)).differentiableOn.inv hden)
      let P : ℕ → HolUnitDisc := fun N ↦ ∑ j ∈ Finset.range N, (c ^ j) • monom 1 j
      have hP_tend : Tendsto P atTop (𝓝 g) := by
        rw [withSeminorms_discExhaustionSeminorm.tendsto_nhds P g]; intro k ε hε
        let s : ℝ := discExhaustionRadius k
        have hs0 : 0 ≤ s := discExhaustionRadius_nonneg k
        have hs1 : s < 1 := discExhaustionRadius_lt_one k
        have hbound : ∀ N : ℕ, discExhaustionSeminorm k (P N - g) ≤ s ^ N / (1 - s) := by
          intro N; rw [discExhaustionSeminorm_apply, discSeminorm_le_iff]; intro z hz
          have hzb := Metric.closedBall_subset_ball hs1 hz
          have hzn : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          have hczn : ‖c * z‖ ≤ s := by
            rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans hzn
          have h1cz : 1 - s ≤ ‖1 - c * z‖ := by
            have := norm_sub_norm_le (1 : ℂ) (c * z); rw [norm_one] at this; linarith
          have hsum_eq : extendDisc (P N - g) z = -(c * z) ^ N / (1 - c * z) := by
            have hP_eval : extendDisc (P N) z = ∑ j ∈ Finset.range N, (c * z) ^ j := by
              dsimp only [P]; rw [extendDisc_finset_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [extendDisc_smul, extendDisc_monom j hzb, mul_pow]
            have hgeom : (∑ j ∈ Finset.range N, (c * z) ^ j) * (1 - c * z) = 1 - (c * z) ^ N := by
              linear_combination -(geom_sum_mul (c * z) N)
            have h1cz_ne : 1 - c * z ≠ 0 := hden z hzb
            rw [extendDisc_sub, hP_eval, extendDisc_ofDisc_of_mem _ _ hzb,
              ← mul_inv_cancel_right₀ h1cz_ne (∑ j ∈ Finset.range N, (c * z) ^ j), hgeom]
            field_simp [h1cz_ne]; ring
          rw [hsum_eq, norm_div, norm_neg, norm_pow]
          exact div_le_div₀ (pow_nonneg hs0 N)
            (pow_le_pow_left₀ (norm_nonneg _) hczn N) (sub_pos.mpr hs1) h1cz
        have ht : Tendsto (fun N ↦ discExhaustionSeminorm k (P N - g)) atTop (𝓝 0) :=
          squeeze_zero (fun N ↦ apply_nonneg _ _) hbound (by
            simpa [zero_div] using
              (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).div_const (1 - s))
        exact (Metric.tendsto_nhds.mp ht ε hε).mono fun N hN ↦ by
          simpa [Real.dist_eq, abs_of_nonneg (apply_nonneg _ _)] using hN
      have hTP_tend :=
        ((continuous_extendDisc_eval hz₀).comp T.continuous).tendsto g |>.comp hP_tend
      have hTP_eval : ∀ N : ℕ, extendDisc (T (P N)) z₀ = (N : ℂ) := fun N ↦ by
        have hT_sum : T (P N) = ∑ j ∈ Finset.range N, (c ^ j) • φ ^ j := by
          dsimp only [P]; rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hmon j]
        rw [hT_sum, extendDisc_finset_sum]
        have h1 : ∀ j ∈ Finset.range N, extendDisc ((c ^ j) • φ ^ j) z₀ = 1 := fun j _ ↦ by
          rw [extendDisc_smul, extendDisc_pow _ _ hz₀, ← mul_pow, inv_mul_cancel₀ hφ0, one_pow]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hdiff := ((hTP_tend.congr hTP_eval).comp (tendsto_add_atTop_nat 1)).sub
        (hTP_tend.congr hTP_eval)
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        sub_self] at hdiff
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdiff)
    refine ⟨φ, hmaps, ContinuousLinearMap.ext fun f ↦ HolOpenDisk.ext_ball fun z hz ↦ ?_⟩
    let S : ℕ → HolUnitDisc := fun N ↦ ProbabilityTheory.taylorPartialSum N f
    have hS_eq : ∀ N : ℕ, S N =
        ∑ j ∈ Finset.range N, (ProbabilityTheory.taylorCoeff j f) • monom 1 j := fun N ↦ by
      refine HolOpenDisk.ext_ball fun w hw ↦ ?_
      have he := ProbabilityTheory.extend_taylorPartialSum_of_mem N f
        (show w ∈ ProbabilityTheory.openDisk 1 from hw)
      dsimp only [S]
      rw [extendDisc_def, he, extendDisc_finset_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [extendDisc_smul, extendDisc_monom j hw]
    have hS_tend : Tendsto S atTop (𝓝 f) := ProbabilityTheory.tendsto_taylorPartialSum f
    have h1 := ((continuous_extendDisc_eval hz).comp T.continuous).tendsto f |>.comp hS_tend
    have h2 := (continuous_extendDisc_eval (hmaps hz)).tendsto f |>.comp hS_tend
    have heq_seq : ∀ N : ℕ, extendDisc (T (S N)) z = extendDisc (S N) (extendDisc φ z) :=
      fun N ↦ by
        have hTS : T (S N) = ∑ j ∈ Finset.range N, (ProbabilityTheory.taylorCoeff j f) • φ ^ j := by
          rw [hS_eq N, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hmon j]
        have he := ProbabilityTheory.extend_taylorPartialSum_of_mem N f
          (show extendDisc φ z ∈ ProbabilityTheory.openDisk 1 from hmaps hz)
        dsimp only [S]
        rw [hTS, extendDisc_finset_sum, extendDisc_def, he]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [extendDisc_smul, extendDisc_pow _ _ hz]
    rw [compOp_apply φ hmaps f hz]
    exact tendsto_nhds_unique (h1.congr heq_seq) h2

end Papers.arxiv_2402_14671

end
