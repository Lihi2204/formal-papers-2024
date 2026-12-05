module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans G Feichtinger, "Upcoming Terminology
   in the World of Function Spaces", arXiv:2410.04437, https://arxiv.org/abs/2410.04437v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans G. Feichtinger,
"Upcoming Terminology in the World of Function Spaces", arXiv:2410.04437 (v1),
https://arxiv.org/abs/2410.04437v1.
Original paper copyright (c) 2024 Hans G. Feichtinger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2410_04437/README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Banach Spaces of Tempered Distributions and Triebel's Norm Classification

This module formalizes Section 2 ("Thoughts inspired by Hans Triebel") of Hans G. Feichtinger,
*Upcoming Terminology in the World of Function Spaces* (`arXiv:2410.04437v1`).

We establish the sequential characterization of continuous linear embeddings `ι : B →ₗ[ℂ] 𝓢'(E, ℂ)`
via test-function evaluations (`continuous_toTemperedDistribution_iff_seq`), verify that classical
Lebesgue, Bessel-potential, Sobolev, and inhomogeneous Besov spaces belong to the family
`IsTemperedDistributionSpace`, prove via De Wilde's closed graph theorem that setwise inclusion of
`𝓢(E, ℂ)` into `(B, ι)` is automatically continuous (`continuous_schwartzInclusionLM`) so that
`StrongDual ℂ B` embeds into `𝓢'(E, ℂ)` whenever `𝓢(E, ℂ)` is dense in `B`, and formalize Triebel's
classification into admissible, regional, and domestic norms together with their Besov, `Lᵖ`, and
`C₀(ℝᵈ) ↪ L^∞(ℝᵈ)` realizations.

## Main declarations

- `Papers.arxiv_2410_04437.IsTemperedDistributionSpace`,
  `Papers.arxiv_2410_04437.continuous_toTemperedDistribution_iff_seq`,
  `Papers.arxiv_2410_04437.isTemperedDistributionSpace_iff_seq`:
  Banach spaces of tempered distributions.
- `Papers.arxiv_2410_04437.isTemperedDistributionSpace_lp`,
  `Papers.arxiv_2410_04437.isTemperedDistributionSpace_besselPotential`,
  `Papers.arxiv_2410_04437.isTemperedDistributionSpace_sobolev`,
  `Papers.arxiv_2410_04437.isTemperedDistributionSpace_besov`: classical function-space instances.
- `Papers.arxiv_2410_04437.schwartzInclusionLM`,
  `Papers.arxiv_2410_04437.continuous_schwartzInclusionLM`,
  `Papers.arxiv_2410_04437.schwartzInclusionCLM`,
  `Papers.arxiv_2410_04437.dualToTemperedDistributionLM`,
  `Papers.arxiv_2410_04437.isTemperedDistributionSpace_strongDual_of_schwartz_dense`,
  `Papers.arxiv_2410_04437.isTemperedDistributionSpace_strongDual_besov`,
  `Papers.arxiv_2410_04437.nontrivial_and_isTemperedDistributionSpace_strongDual_besov`:
  closed-graph automatic continuity, dual embedding under Schwartz density, and Besov instantiation
  (`p, q < ∞`).
- `Papers.arxiv_2410_04437.IsRegionalExtendedNorm`, `Papers.arxiv_2410_04437.RegionalSpace`,
  `Papers.arxiv_2410_04437.IsRegionalNorm`, `Papers.arxiv_2410_04437.IsExtendedNorm`,
  `Papers.arxiv_2410_04437.IsSolidMeasurableNorm`,
  `Papers.arxiv_2410_04437.aeEqFunLpRegionalEquiv`,
  `Papers.arxiv_2410_04437.lpRegionalEquiv`,
  `Papers.arxiv_2410_04437.isRegionalNorm_eLpNorm`: regional and solid norms.
- `Papers.arxiv_2410_04437.AdmissibleSpace`, `Papers.arxiv_2410_04437.IsAdmissibleTemperedNorm`,
  `Papers.arxiv_2410_04437.admissibleRegionalEquiv`, `Papers.arxiv_2410_04437.distrLpENorm`,
  `Papers.arxiv_2410_04437.besovENorm`, `Papers.arxiv_2410_04437.besovAdmissibleEquiv`,
  `Papers.arxiv_2410_04437.isAdmissibleTemperedNorm_besovENorm`:
  admissible norms and Besov spaces.
- `Papers.arxiv_2410_04437.AreDomesticNorms`,
  `Papers.arxiv_2410_04437.equivalence_areDomesticNorms`,
  `Papers.arxiv_2410_04437.areDomesticNorms_besov_bumpEquiv`,
  `Papers.arxiv_2410_04437.c0ToLpInftyLI`,
  `Papers.arxiv_2410_04437.isClosed_range_c0ToLpInftyLI`,
  `Papers.arxiv_2410_04437.const_one_toLp_not_mem_range_c0ToLpInftyLI`,
  `Papers.arxiv_2410_04437.const_one_bounded_continuous_not_c0_euclideanSpace`:
  domestic norms and `C₀(ℝᵈ)`.

## Source correspondence

- `FeiLEPFunc24BB.tex` (`arXiv:2410.04437v1`, Section 2):
  - Equation (`\label{BembSCP}`, ll. 237–243): `IsTemperedDistributionSpace`,
    `continuous_toTemperedDistribution_iff_seq`, `isTemperedDistributionSpace_iff_seq`.
  - Classical spaces (ll. 244–246): `isTemperedDistributionSpace_lp`,
    `isTemperedDistributionSpace_besselPotential`, `isTemperedDistributionSpace_sobolev`,
    `isTemperedDistributionSpace_besov`.
  - Dual embedding (ll. 246–248): `schwartzInclusionLM`, `continuous_schwartzInclusionLM`,
    `schwartzInclusionCLM`, `dualToTemperedDistributionLM`,
    `isTemperedDistributionSpace_strongDual_of_schwartz_dense`,
    `isTemperedDistributionSpace_strongDual_besov`,
    `nontrivial_and_isTemperedDistributionSpace_strongDual_besov`.
  - Regional & solid norms (ll. 266, 273–278): `IsRegionalExtendedNorm`, `RegionalSpace`,
    `IsRegionalNorm`, `IsSolidMeasurableNorm`, `aeEqFunLpRegionalEquiv`, `lpRegionalEquiv`,
    `isRegionalNorm_eLpNorm`.
  - Admissible norms & Besov spaces (ll. 263–265, 283–288): `IsExtendedNorm`, `AdmissibleSpace`,
    `IsAdmissibleTemperedNorm`, `admissibleRegionalEquiv`,
    `IsAdmissibleTemperedNorm.isRegionalNorm_top`, `distrLpENorm`, `besovENorm`,
    `besovAdmissibleEquiv`, `isAdmissibleTemperedNorm_besovENorm`.
  - Domestic norms & `C₀(ℝᵈ)` vs `L^∞(ℝᵈ)` (ll. 267–269, 291–298): `AreDomesticNorms`,
    `equivalence_areDomesticNorms`, `areDomesticNorms_besov_bumpEquiv`, `c0ToLpInftyLI`,
    `isClosed_range_c0ToLpInftyLI`, `not_tendsto_const_one_cocompact_euclideanSpace`,
    `const_one_toLp_not_mem_range_c0ToLpInftyLI`,
    `const_one_bounded_continuous_not_c0_euclideanSpace`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory TemperedDistribution Topology
open scoped BoundedContinuousFunction ComplexOrder ENNReal NNReal SchwartzMap ZeroAtInfty
  BesselPotentialSpace

namespace Papers.arxiv_2410_04437

/-! ### 1. Banach spaces of tempered distributions and sequential continuity -/

section TemperedDistributionSpace

/-- Sequential characterization of continuity into tempered distributions: a `ℂ`-linear map
`ι : B →ₗ[ℂ] 𝓢'(E, ℂ)` from a complex normed space `B` into `𝓢'(E, ℂ)` is continuous if and only
if every norm-null sequence `f : ℕ → B` satisfies `ι (f n) k → 0` for all `k ∈ 𝓢(E, ℂ)`. -/
theorem continuous_toTemperedDistribution_iff_seq {E B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (ι : B →ₗ[ℂ] 𝓢'(E, ℂ)) :
    Continuous ι ↔
      ∀ f : ℕ → B, Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0) →
        ∀ k : 𝓢(E, ℂ), Tendsto (fun n ↦ ι (f n) k) atTop (𝓝 0) := by
  constructor
  · intro hι f hf k
    have hf0 : Tendsto f atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hf
    have hι0 : Tendsto ι (𝓝 0) (𝓝 (0 : 𝓢'(E, ℂ))) := map_zero ι ▸ hι.tendsto (0 : B)
    exact (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp (hι0.comp hf0) k).congr
      fun _ ↦ rfl
  · intro hseq
    refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun k ↦ ?_
    let φk : B →+ ℂ := { toFun b := ι b k, map_zero' := by simp, map_add' _ _ := by simp }
    change Continuous φk
    refine continuous_of_continuousAt_zero φk ?_
    rw [ContinuousAt, map_zero, tendsto_nhds_iff_seq_tendsto]
    exact fun f hf ↦ hseq f (tendsto_zero_iff_norm_tendsto_zero.mp hf) k

/-- A complex Banach space `B` with a `ℂ`-linear map `ι : B →ₗ[ℂ] 𝓢'(E, ℂ)` is a **Banach space of
tempered distributions** if `ι` is injective and continuous into `𝓢'(E, ℂ)`. -/
def IsTemperedDistributionSpace {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (ι : B →ₗ[ℂ] 𝓢'(E, ℂ)) : Prop :=
  Function.Injective ι ∧ Continuous ι

section Basic

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Definitional unfolding of `Papers.arxiv_2410_04437.IsTemperedDistributionSpace`. -/
theorem isTemperedDistributionSpace_def (ι : B →ₗ[ℂ] 𝓢'(E, ℂ)) :
    IsTemperedDistributionSpace ι = (Function.Injective ι ∧ Continuous ι) := rfl

@[simp, grind =] theorem isTemperedDistributionSpace_iff {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)} :
    IsTemperedDistributionSpace ι ↔ Function.Injective ι ∧ Continuous ι := Iff.rfl

/-- Underlying injectivity of `ι` for `IsTemperedDistributionSpace ι`. -/
theorem IsTemperedDistributionSpace.injective {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)}
    (h : IsTemperedDistributionSpace ι) : Function.Injective ι := h.1

/-- Underlying continuity of `ι` for `IsTemperedDistributionSpace ι`. -/
theorem IsTemperedDistributionSpace.continuous {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)}
    (h : IsTemperedDistributionSpace ι) : Continuous ι := h.2

/-- Bundled continuous `ℂ`-linear map `B →L[ℂ] 𝓢'(E, ℂ)` from `IsTemperedDistributionSpace`. -/
def IsTemperedDistributionSpace.toCLM {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)}
    (h : IsTemperedDistributionSpace ι) : B →L[ℂ] 𝓢'(E, ℂ) :=
  ⟨ι, h.continuous⟩

/-- Definitional construction of `IsTemperedDistributionSpace.toCLM`. -/
theorem IsTemperedDistributionSpace.toCLM_def {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)}
    (h : IsTemperedDistributionSpace ι) : h.toCLM = ⟨ι, h.continuous⟩ := rfl

@[simp, grind =] theorem IsTemperedDistributionSpace.toCLM_apply {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)}
    (h : IsTemperedDistributionSpace ι) (f : B) : h.toCLM f = ι f := rfl

@[simp] theorem IsTemperedDistributionSpace.toCLM_toLinearMap {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)}
    (h : IsTemperedDistributionSpace ι) : h.toCLM.toLinearMap = ι := rfl

/-- Injectivity of `h.toCLM`. -/
theorem IsTemperedDistributionSpace.toCLM_injective {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)}
    (h : IsTemperedDistributionSpace ι) : Function.Injective h.toCLM := h.injective

/-- Sequential characterization of `IsTemperedDistributionSpace ι` via injectivity and test-function
convergence `‖f n‖ → 0 ⇒ ι (f n) k → 0` for all `k ∈ 𝓢(E, ℂ)`. -/
theorem isTemperedDistributionSpace_iff_seq (ι : B →ₗ[ℂ] 𝓢'(E, ℂ)) :
    IsTemperedDistributionSpace ι ↔
      Function.Injective ι ∧
        ∀ f : ℕ → B, Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0) →
          ∀ k : 𝓢(E, ℂ), Tendsto (fun n ↦ ι (f n) k) atTop (𝓝 0) := by
  rw [isTemperedDistributionSpace_iff, continuous_toTemperedDistribution_iff_seq]

end Basic

end TemperedDistributionSpace

/-! ### 2. Classical function spaces as Banach spaces of tempered distributions -/

section ClassicalSpaces

/-- For every `d : ℕ` and `1 ≤ p ≤ ∞`, `Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))` is a
Banach space of tempered distributions via `MeasureTheory.Lp.toTemperedDistributionCLM`. -/
theorem isTemperedDistributionSpace_lp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsTemperedDistributionSpace
      (Lp.toTemperedDistributionCLM ℂ
        (volume : Measure (EuclideanSpace ℝ (Fin d))) p).toLinearMap :=
  ⟨LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot,
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) p).continuous⟩

/-- For every `d : ℕ`, `s : ℝ`, and `1 ≤ p ≤ ∞`, `H^{s, p}(EuclideanSpace ℝ (Fin d), ℂ)` is a
Banach space of tempered distributions via `BesselPotentialSpace.toDistrCLM`. -/
theorem isTemperedDistributionSpace_besselPotential (d : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsTemperedDistributionSpace
      (BesselPotentialSpace.toDistrCLM (EuclideanSpace ℝ (Fin d)) ℂ s p).toLinearMap :=
  ⟨BesselPotentialSpace.toDistrCLM_injective,
    (BesselPotentialSpace.toDistrCLM (EuclideanSpace ℝ (Fin d)) ℂ s p).continuous⟩

/-- For every `d : ℕ` and `s : ℝ`, the Sobolev space `H^{s}(EuclideanSpace ℝ (Fin d))` (`p = 2`) is
a Banach space of tempered distributions via `BesselPotentialSpace.toDistrCLM`. -/
theorem isTemperedDistributionSpace_sobolev (d : ℕ) (s : ℝ) :
    IsTemperedDistributionSpace
      (BesselPotentialSpace.toDistrCLM (EuclideanSpace ℝ (Fin d)) ℂ s 2).toLinearMap :=
  isTemperedDistributionSpace_besselPotential d s 2

/-- For every `d : ℕ`, bump `φ`, `s : ℝ`, and `1 ≤ p, q ≤ ∞`, `TauCeti.BesovSpace ℂ φ s p q` is a
Banach space of tempered distributions via `TauCeti.BesovSpace.toDistrCLM`. -/
theorem isTemperedDistributionSpace_besov (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsTemperedDistributionSpace (TauCeti.BesovSpace.toDistrCLM ℂ φ s p q).toLinearMap :=
  ⟨TauCeti.BesovSpace.toDistrCLM_injective ℂ φ s p q,
    (TauCeti.BesovSpace.toDistrCLM ℂ φ s p q).continuous⟩

end ClassicalSpaces

/-! ### 3. Closed-graph automatic continuity of Schwartz inclusions and dual-space embeddings -/

section DualTemperedSpace

private theorem isScalarTower_real_complex {M : Type*} [AddCommGroup M] [Module ℂ M] :
    let _ : Module ℝ M := Module.compHom M (algebraMap ℝ ℂ)
    IsScalarTower ℝ ℂ M := by
  let _ : Module ℝ M := Module.compHom M (algebraMap ℝ ℂ)
  refine ⟨fun r c x ↦ ?_⟩
  rw [Algebra.smul_def]
  change (algebraMap ℝ ℂ r * c) • x = algebraMap ℝ ℂ r • (c • x)
  rw [mul_smul]

section General

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
  [(volume : Measure E).HasTemperateGrowth]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {ι : B →ₗ[ℂ] 𝓢'(E, ℂ)} (hι : IsTemperedDistributionSpace ι)
  (hrange : ∀ k : 𝓢(E, ℂ), SchwartzMap.toTemperedDistributionCLM E ℂ volume k ∈ Set.range ι)

/-- Unique `ℂ`-linear map `𝓢(E, ℂ) →ₗ[ℂ] B` induced when a Banach space `(B, ι)` of tempered
distributions contains the canonical image of every Schwartz function `k ∈ 𝓢(E, ℂ)`. -/
def schwartzInclusionLM : 𝓢(E, ℂ) →ₗ[ℂ] B where
  toFun k := (hrange k).choose
  map_add' k₁ k₂ := hι.injective <| by
    calc ι (hrange (k₁ + k₂)).choose
        = SchwartzMap.toTemperedDistributionCLM E ℂ volume (k₁ + k₂) :=
          (hrange (k₁ + k₂)).choose_spec
      _ = SchwartzMap.toTemperedDistributionCLM E ℂ volume k₁ +
            SchwartzMap.toTemperedDistributionCLM E ℂ volume k₂ := map_add _ _ _
      _ = ι (hrange k₁).choose + ι (hrange k₂).choose := by
          rw [(hrange k₁).choose_spec, (hrange k₂).choose_spec]
      _ = ι ((hrange k₁).choose + (hrange k₂).choose) := (map_add ι _ _).symm
  map_smul' c k := hι.injective <| by
    calc ι (hrange (c • k)).choose
        = SchwartzMap.toTemperedDistributionCLM E ℂ volume (c • k) :=
          (hrange (c • k)).choose_spec
      _ = c • SchwartzMap.toTemperedDistributionCLM E ℂ volume k := map_smul _ _ _
      _ = c • ι (hrange k).choose := by rw [(hrange k).choose_spec]
      _ = ι ((RingHom.id ℂ) c • (hrange k).choose) := (map_smul ι c _).symm

/-- Evaluation of `schwartzInclusionLM` on `k ∈ 𝓢(E, ℂ)`. -/
theorem schwartzInclusionLM_def (k : 𝓢(E, ℂ)) :
    schwartzInclusionLM hι hrange k = (hrange k).choose := rfl

@[simp, grind =] theorem apply_schwartzInclusionLM (k : 𝓢(E, ℂ)) :
    ι (schwartzInclusionLM hι hrange k) = SchwartzMap.toTemperedDistributionCLM E ℂ volume k :=
  (hrange k).choose_spec

/-- Uniqueness characterization of `schwartzInclusionLM hι hrange k`. -/
theorem schwartzInclusionLM_eq_iff {k : 𝓢(E, ℂ)} {b : B} :
    schwartzInclusionLM hι hrange k = b ↔
      ι b = SchwartzMap.toTemperedDistributionCLM E ℂ volume k :=
  ⟨fun h ↦ h ▸ apply_schwartzInclusionLM hι hrange k,
   fun h ↦ hι.injective ((apply_schwartzInclusionLM hι hrange k).trans h.symm)⟩

variable [CompleteSpace B]

/-- **Automatic continuity of Schwartz inclusion via De Wilde's closed graph theorem**: whenever a
Banach space `(B, ι)` of tempered distributions contains `𝓢(E, ℂ)` setwise in `𝓢'(E, ℂ)`, the
induced linear map `schwartzInclusionLM hι hrange : 𝓢(E, ℂ) →ₗ[ℂ] B` is automatically continuous. -/
theorem continuous_schwartzInclusionLM : Continuous (schwartzInclusionLM hι hrange) := by
  have hFrS : IsFrechetSpace ℂ 𝓢(E, ℂ) := SchwartzMap.isFrechetSpace
  have hFrB : IsFrechetSpace ℂ B := IsFrechetSpace.of_normed
  have : IsUniformAddGroup 𝓢(E, ℂ) := hFrS.isUniformAddGroup
  have : FirstCountableTopology 𝓢(E, ℂ) := hFrS.firstCountableTopology
  have : BaireSpace 𝓢(E, ℂ) := hFrS.baireSpace
  have : ContinuousSMul ℂ 𝓢(E, ℂ) := (PolynormableSpace.withSeminorms ℂ 𝓢(E, ℂ)).continuousSMul
  let _ : Module ℝ B := Module.compHom B (algebraMap ℝ ℂ)
  have : IsScalarTower ℝ ℂ B := isScalarTower_real_complex
  have : LocallyConvexSpace ℝ B := hFrB.locallyConvexSpace
  have : WebbedSpace ℂ B := WebbedSpace.of_complete_firstCountable_polynormable
  refine (schwartzInclusionLM hι hrange).continuous_of_isClosed_graph_webbed ?_
  have hgraph : ((schwartzInclusionLM hι hrange).graph : Set (𝓢(E, ℂ) × B)) =
      {p : 𝓢(E, ℂ) × B | ι p.2 = SchwartzMap.toTemperedDistributionCLM E ℂ volume p.1} := by
    ext ⟨k, b⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h ▸ apply_schwartzInclusionLM hι hrange k,
      fun h ↦ (schwartzInclusionLM_eq_iff hι hrange).mpr h |>.symm⟩
  rw [hgraph]
  exact isClosed_eq (hι.continuous.comp continuous_snd)
    ((SchwartzMap.toTemperedDistributionCLM E ℂ volume).continuous.comp continuous_fst)

/-- Bundled continuous `ℂ`-linear inclusion `𝓢(E, ℂ) →L[ℂ] B` when `(B, ι)` contains `𝓢(E, ℂ)`. -/
def schwartzInclusionCLM : 𝓢(E, ℂ) →L[ℂ] B :=
  ⟨schwartzInclusionLM hι hrange, continuous_schwartzInclusionLM hι hrange⟩

/-- Definitional construction of `schwartzInclusionCLM`. -/
theorem schwartzInclusionCLM_def :
    schwartzInclusionCLM hι hrange =
      ⟨schwartzInclusionLM hι hrange, continuous_schwartzInclusionLM hι hrange⟩ := rfl

@[simp, grind =] theorem schwartzInclusionCLM_apply (k : 𝓢(E, ℂ)) :
    schwartzInclusionCLM hι hrange k = schwartzInclusionLM hι hrange k := rfl

@[simp] theorem schwartzInclusionCLM_toLinearMap :
    (schwartzInclusionCLM hι hrange).toLinearMap = schwartzInclusionLM hι hrange := rfl

theorem apply_schwartzInclusionCLM (k : 𝓢(E, ℂ)) :
    ι (schwartzInclusionCLM hι hrange k) =
      SchwartzMap.toTemperedDistributionCLM E ℂ volume k :=
  apply_schwartzInclusionLM hι hrange k

/-- Canonical `ℂ`-linear restriction `StrongDual ℂ B →ₗ[ℂ] 𝓢'(E, ℂ)` sending `φ ∈ B'` to
`φ ∘ schwartzInclusionCLM hι hrange` in `𝓢'(E, ℂ)`. -/
def dualToTemperedDistributionLM : StrongDual ℂ B →ₗ[ℂ] 𝓢'(E, ℂ) where
  toFun φ := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ
    (φ.comp (schwartzInclusionCLM hι hrange))
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

/-- Definitional action of `dualToTemperedDistributionLM`. -/
theorem dualToTemperedDistributionLM_def (φ : StrongDual ℂ B) :
    dualToTemperedDistributionLM hι hrange φ =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ
        (φ.comp (schwartzInclusionCLM hι hrange)) := rfl

@[simp, grind =] theorem dualToTemperedDistributionLM_apply (φ : StrongDual ℂ B) (k : 𝓢(E, ℂ)) :
    dualToTemperedDistributionLM hι hrange φ k = φ (schwartzInclusionLM hι hrange k) := rfl

/-- Continuity of `dualToTemperedDistributionLM hι hrange` into `𝓢'(E, ℂ)`. -/
theorem continuous_dualToTemperedDistributionLM :
    Continuous (dualToTemperedDistributionLM hι hrange) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun k ↦
    (ContinuousLinearMap.apply ℂ ℂ (schwartzInclusionLM hι hrange k)).continuous

/-- **Dual Banach space belongs to the tempered-distribution family when `𝓢` is dense**: if `(B, ι)`
is a Banach space of tempered distributions containing `𝓢(E, ℂ)` with dense range in `B`, then
`StrongDual ℂ B` satisfies `IsTemperedDistributionSpace` via `dualToTemperedDistributionLM`. -/
theorem isTemperedDistributionSpace_strongDual_of_schwartz_dense
    (hdense : Dense (Set.range (schwartzInclusionLM hι hrange))) :
    IsTemperedDistributionSpace (dualToTemperedDistributionLM hι hrange) := by
  refine ⟨fun φ ψ hφψ ↦ ?_, continuous_dualToTemperedDistributionLM hι hrange⟩
  have heval : ∀ k : 𝓢(E, ℂ),
      φ (schwartzInclusionLM hι hrange k) = ψ (schwartzInclusionLM hι hrange k) := fun k ↦ by
    simpa only [dualToTemperedDistributionLM_apply] using congr($hφψ k)
  exact ContinuousLinearMap.ext (congrFun
    (DenseRange.equalizer hdense φ.continuous ψ.continuous (funext heval)))

end General

section BesovDualInstantiation

/-- Every `k ∈ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` lies in the range of
`TauCeti.BesovSpace.toDistrCLM ℂ φ s p q`. -/
theorem schwartz_mem_range_besovToDistr (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (k : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin d)) ℂ volume k ∈
      Set.range (TauCeti.BesovSpace.toDistrCLM ℂ φ s p q).toLinearMap :=
  ⟨SchwartzMap.toBesovSpaceCLM ℂ φ s p q k, by simp⟩

/-- On `TauCeti.BesovSpace ℂ φ s p q`, `schwartzInclusionLM` equals
`(SchwartzMap.toBesovSpaceCLM ℂ φ s p q).toLinearMap`. -/
theorem schwartzInclusionLM_besov_eq (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    schwartzInclusionLM (isTemperedDistributionSpace_besov d φ s p q)
      (schwartz_mem_range_besovToDistr d φ s p q) =
      (SchwartzMap.toBesovSpaceCLM ℂ φ s p q).toLinearMap := by
  ext1 k; rw [schwartzInclusionLM_eq_iff]; simp

/-- When `1 ≤ p, q < ∞`, `schwartzInclusionLM` has dense range in `TauCeti.BesovSpace ℂ φ s p q`. -/
theorem dense_range_schwartzInclusionLM_besov (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    Dense (Set.range (schwartzInclusionLM (isTemperedDistributionSpace_besov d φ s p q)
      (schwartz_mem_range_besovToDistr d φ s p q))) := by
  rw [schwartzInclusionLM_besov_eq]
  exact SchwartzMap.denseRange_toBesovSpaceCLM φ s hp hq

/-- For every `d : ℕ`, bump `φ`, `s : ℝ`, and `1 ≤ p, q < ∞`, the strong dual
`StrongDual ℂ (TauCeti.BesovSpace ℂ φ s p q)` is a Banach space of tempered distributions via
`dualToTemperedDistributionLM`. -/
theorem isTemperedDistributionSpace_strongDual_besov (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    IsTemperedDistributionSpace
      (dualToTemperedDistributionLM (isTemperedDistributionSpace_besov d φ s p q)
        (schwartz_mem_range_besovToDistr d φ s p q)) :=
  isTemperedDistributionSpace_strongDual_of_schwartz_dense
    (isTemperedDistributionSpace_besov d φ s p q)
    (schwartz_mem_range_besovToDistr d φ s p q)
    (dense_range_schwartzInclusionLM_besov d φ s hp hq)

private theorem nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
  simp at h0

/-- Non-degenerate intended-domain instantiation (`d ≥ 1`, `1 ≤ p, q < ∞`): both
`EuclideanSpace ℝ (Fin d)` and `StrongDual ℂ (TauCeti.BesovSpace ℂ φ s p q)` are nontrivial, and
the strong dual is a Banach space of tempered distributions via `dualToTemperedDistributionLM`. -/
theorem nontrivial_and_isTemperedDistributionSpace_strongDual_besov (d : ℕ) [NeZero d]
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) ∧
      Nontrivial (StrongDual ℂ (TauCeti.BesovSpace ℂ φ s p q)) ∧
      IsTemperedDistributionSpace
        (dualToTemperedDistributionLM (isTemperedDistributionSpace_besov d φ s p q)
          (schwartz_mem_range_besovToDistr d φ s p q)) := by
  refine ⟨nontrivial_euclideanSpace_of_neZero d, ?_,
    isTemperedDistributionSpace_strongDual_besov d φ s hp hq⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : TauCeti.BesovSpace ℂ φ s p q)
  obtain ⟨g, hg1, -⟩ := exists_dual_vector ℂ u (norm_ne_zero_iff.mpr hu)
  exact ⟨0, g, fun h ↦ by rw [← h, norm_zero] at hg1; exact zero_ne_one hg1⟩

end BesovDualInstantiation

end DualTemperedSpace

/-! ### 4. Regional norms, solid measurable-function norms, and Lebesgue spaces -/

section RegionalAndSolidNorms

private theorem completeSpace_of_linearIsometryEquiv {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] (e : A ≃ₗᵢ[ℂ] B) : CompleteSpace A :=
  UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦
    let ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    ⟨e.symm b, e.isometry.isUniformInducing.isInducing.tendsto_nhds_iff.mpr (by simpa using hb)⟩

/-- An **extended norm restricted to a `ℂ`-submodule `R ≤ V`**: `ρ : V → ℝ≥0∞` vanishes at `0` and
satisfies faithfulness, `ℂ`-homogeneity, and subadditivity on the region `R`. -/
class IsRegionalExtendedNorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : Submodule ℂ V) (ρ : V → ℝ≥0∞) : Prop where
  /-- Vanishing at `0`. -/
  map_zero : ρ 0 = 0
  /-- Faithfulness on the region `R`. -/
  eq_zero_of_map_eq_zero : ∀ {f : V}, f ∈ R → ρ f = 0 → f = 0
  /-- `ℂ`-homogeneity on the region `R`. -/
  map_smul : ∀ (c : ℂ) {f : V}, f ∈ R → ρ (c • f) = ‖c‖ₑ * ρ f
  /-- Subadditivity on the region `R`. -/
  map_add_le : ∀ {f g : V}, f ∈ R → g ∈ R → ρ (f + g) ≤ ρ f + ρ g

@[simp, grind =] theorem isRegionalExtendedNorm_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Submodule ℂ V} {ρ : V → ℝ≥0∞} :
    IsRegionalExtendedNorm R ρ ↔
      ρ 0 = 0 ∧ (∀ {f : V}, f ∈ R → ρ f = 0 → f = 0) ∧
        (∀ (c : ℂ) {f : V}, f ∈ R → ρ (c • f) = ‖c‖ₑ * ρ f) ∧
        ∀ {f g : V}, f ∈ R → g ∈ R → ρ (f + g) ≤ ρ f + ρ g :=
  ⟨fun h ↦ ⟨h.map_zero, h.eq_zero_of_map_eq_zero, h.map_smul, h.map_add_le⟩,
   fun ⟨h0, heq, hsmul, hadd⟩ ↦ ⟨h0, heq, hsmul, hadd⟩⟩

/-- The **regional space** `{f ∈ R | ρ f < ∞}` cut out inside `R : Submodule ℂ V` by `ρ`. -/
@[ext]
structure RegionalSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : Submodule ℂ V) (ρ : V → ℝ≥0∞) where
  /-- Underlying element of `V`. -/
  val : V
  /-- Membership in the testing region `R`. -/
  mem : val ∈ R
  /-- Finiteness of `ρ` on `val`. -/
  apply_lt_top : ρ val < ∞

namespace RegionalSpace

section Unconditional

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Submodule ℂ V} {ρ : V → ℝ≥0∞}

/-- Canonical bijection between `RegionalSpace R ρ` and `{f : V // f ∈ R ∧ ρ f < ∞}`. -/
def equivSubtype (R : Submodule ℂ V) (ρ : V → ℝ≥0∞) :
    RegionalSpace R ρ ≃ {f : V // f ∈ R ∧ ρ f < ∞} where
  toFun f := ⟨f.val, f.mem, f.apply_lt_top⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (R : Submodule ℂ V) (ρ : V → ℝ≥0∞)
    (f : RegionalSpace R ρ) : equivSubtype R ρ f = ⟨f.val, f.mem, f.apply_lt_top⟩ := rfl

@[simp, grind =] theorem equivSubtype_symm_apply (R : Submodule ℂ V) (ρ : V → ℝ≥0∞)
    (f : {f : V // f ∈ R ∧ ρ f < ∞}) :
    (equivSubtype R ρ).symm f = ⟨f.1, f.2.1, f.2.2⟩ := rfl

/-- Norm `‖f‖ = (ρ f.val).toReal` on `RegionalSpace R ρ`. -/
instance instNorm : Norm (RegionalSpace R ρ) where norm f := (ρ f.val).toReal
/-- Distance `dist f g = (ρ (f.val - g.val)).toReal` on `RegionalSpace R ρ`. -/
instance instDist : Dist (RegionalSpace R ρ) where dist f g := (ρ (f.val - g.val)).toReal

@[simp, grind =] theorem norm_def (f : RegionalSpace R ρ) : ‖f‖ = (ρ f.val).toReal := rfl
theorem dist_def (f g : RegionalSpace R ρ) : dist f g = (ρ (f.val - g.val)).toReal := rfl

end Unconditional

section Normed

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem apply_neg_of_mem (R : Submodule ℂ V) (ρ : V → ℝ≥0∞)
    [IsRegionalExtendedNorm R ρ] {x : V} (hx : x ∈ R) : ρ (-x) = ρ x := by
  rw [← neg_one_smul ℂ x, IsRegionalExtendedNorm.map_smul (R := R) (ρ := ρ) (-1 : ℂ) hx]; simp

variable {R : Submodule ℂ V} {ρ : V → ℝ≥0∞} [IsRegionalExtendedNorm R ρ]

/-- Zero element of `RegionalSpace R ρ`. -/
instance instZero : Zero (RegionalSpace R ρ) where
  zero := ⟨0, R.zero_mem, by
    rw [IsRegionalExtendedNorm.map_zero (R := R) (ρ := ρ)]; exact ENNReal.zero_lt_top⟩

/-- Addition on `RegionalSpace R ρ`. -/
instance instAdd : Add (RegionalSpace R ρ) where
  add f g := ⟨f.val + g.val, R.add_mem f.mem g.mem,
    (IsRegionalExtendedNorm.map_add_le (R := R) (ρ := ρ) f.mem g.mem).trans_lt
      (ENNReal.add_lt_top.mpr ⟨f.apply_lt_top, g.apply_lt_top⟩)⟩

/-- Negation on `RegionalSpace R ρ`. -/
instance instNeg : Neg (RegionalSpace R ρ) where
  neg f := ⟨-f.val, R.neg_mem f.mem, by rw [apply_neg_of_mem R ρ f.mem]; exact f.apply_lt_top⟩

/-- Subtraction on `RegionalSpace R ρ`. -/
instance instSub : Sub (RegionalSpace R ρ) where
  sub f g := ⟨f.val - g.val, R.sub_mem f.mem g.mem, by
    rw [sub_eq_add_neg]
    exact (IsRegionalExtendedNorm.map_add_le (R := R) (ρ := ρ) f.mem (R.neg_mem g.mem)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨f.apply_lt_top,
        (apply_neg_of_mem R ρ g.mem).symm ▸ g.apply_lt_top⟩)⟩

/-- Scalar multiplication by `ℂ` on `RegionalSpace R ρ`. -/
instance instSMulComplex : SMul ℂ (RegionalSpace R ρ) where
  smul c f := ⟨c • f.val, R.smul_mem c f.mem, by
    rw [IsRegionalExtendedNorm.map_smul (R := R) (ρ := ρ) c f.mem]
    exact ENNReal.mul_lt_top eNorm_lt_top f.apply_lt_top⟩

/-- Scalar multiplication by `ℕ` on `RegionalSpace R ρ`. -/
instance instSMulNat : SMul ℕ (RegionalSpace R ρ) where smul n f := (n : ℂ) • f
/-- Scalar multiplication by `ℤ` on `RegionalSpace R ρ`. -/
instance instSMulInt : SMul ℤ (RegionalSpace R ρ) where smul n f := (n : ℂ) • f

@[simp, grind =] theorem val_zero : (0 : RegionalSpace R ρ).val = 0 := rfl
@[simp, grind =] theorem val_add (f g : RegionalSpace R ρ) : (f + g).val = f.val + g.val := rfl
@[simp, grind =] theorem val_neg (f : RegionalSpace R ρ) : (-f).val = -f.val := rfl
@[simp, grind =] theorem val_sub (f g : RegionalSpace R ρ) : (f - g).val = f.val - g.val := rfl
@[simp, grind =] theorem val_smul (c : ℂ) (f : RegionalSpace R ρ) : (c • f).val = c • f.val := rfl
@[simp] theorem val_nsmul (n : ℕ) (f : RegionalSpace R ρ) : (n • f).val = n • f.val :=
  Nat.cast_smul_eq_nsmul ℂ n f.val
@[simp] theorem val_zsmul (n : ℤ) (f : RegionalSpace R ρ) : (n • f).val = n • f.val :=
  Int.cast_smul_eq_zsmul ℂ n f.val

/-- Additive commutative group structure on `RegionalSpace R ρ`. -/
instance instAddCommGroup : AddCommGroup (RegionalSpace R ρ) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ RegionalSpace.ext) val_zero val_add val_neg
    val_sub (fun f n ↦ val_nsmul n f) fun f n ↦ val_zsmul n f

/-- Complex vector space structure on `RegionalSpace R ρ`. -/
instance instModuleComplex : Module ℂ (RegionalSpace R ρ) :=
  Function.Injective.module ℂ (⟨⟨val, val_zero⟩, val_add⟩ : RegionalSpace R ρ →+ V)
    (fun _ _ ↦ RegionalSpace.ext) val_smul

/-- Normed additive commutative group structure on `RegionalSpace R ρ` induced by `ρ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (RegionalSpace R ρ) where
  toAddCommGroup := instAddCommGroup
  norm := Norm.norm
  dist := Dist.dist
  dist_self f := by simp [dist_def, IsRegionalExtendedNorm.map_zero (R := R) (ρ := ρ)]
  dist_comm f g := by
    rw [dist_def, dist_def, ← neg_sub g.val f.val, apply_neg_of_mem R ρ (R.sub_mem g.mem f.mem)]
  dist_triangle f g h := by
    rw [dist_def, dist_def, dist_def]
    have hsub : f.val - h.val = (f.val - g.val) + (g.val - h.val) :=
      (sub_add_sub_cancel f.val g.val h.val).symm
    have h1 : ρ (f.val - g.val) ≠ ∞ := (f - g).apply_lt_top.ne
    have h2 : ρ (g.val - h.val) ≠ ∞ := (g - h).apply_lt_top.ne
    rw [hsub, ← ENNReal.toReal_add h1 h2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
      (IsRegionalExtendedNorm.map_add_le (R := R) (ρ := ρ)
        (R.sub_mem f.mem g.mem) (R.sub_mem g.mem h.mem))
  eq_of_dist_eq_zero {f g} h := by
    rw [dist_def, ENNReal.toReal_eq_zero_iff] at h
    rcases h with h0 | htop
    · exact RegionalSpace.ext (sub_eq_zero.mp
        (IsRegionalExtendedNorm.eq_zero_of_map_eq_zero (R := R) (ρ := ρ)
          (R.sub_mem f.mem g.mem) h0))
    · exact absurd htop (f - g).apply_lt_top.ne
  dist_eq f g := by
    rw [dist_def, norm_def, val_add, val_neg, neg_add_eq_sub, ← neg_sub g.val f.val,
      apply_neg_of_mem R ρ (R.sub_mem g.mem f.mem)]

/-- Complex normed space structure on `RegionalSpace R ρ`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (RegionalSpace R ρ) where
  toModule := instModuleComplex
  norm_smul_le c f := by
    rw [norm_def, val_smul, IsRegionalExtendedNorm.map_smul (R := R) (ρ := ρ) c f.mem,
      ENNReal.toReal_mul, toReal_eNorm, norm_def]

variable (R ρ) in
/-- Forgetful `ℂ`-linear inclusion of `RegionalSpace R ρ` into `V`. -/
def valLM : RegionalSpace R ρ →ₗ[ℂ] V := ⟨⟨val, val_add⟩, val_smul⟩

/-- Definitional action of `RegionalSpace.valLM`. -/
theorem valLM_def (f : RegionalSpace R ρ) : valLM R ρ f = f.val := rfl
@[simp, grind =] theorem valLM_apply (f : RegionalSpace R ρ) : valLM R ρ f = f.val := rfl

variable (R ρ) in
/-- Injectivity of `RegionalSpace.valLM R ρ`. -/
theorem valLM_injective : Function.Injective (valLM R ρ) := fun _ _ ↦ RegionalSpace.ext

end Normed

end RegionalSpace

/-- Triebel's **regional norm** on a `ℂ`-submodule `R ≤ V`: an extended norm on `R` whose
finiteness locus `RegionalSpace R ρ = {f ∈ R | ρ f < ∞}` with `‖f‖ = (ρ f).toReal` is complete. -/
class IsRegionalNorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : Submodule ℂ V) (ρ : V → ℝ≥0∞) : Prop extends IsRegionalExtendedNorm R ρ where
  /-- Completeness of `RegionalSpace R ρ` under `‖f‖ = (ρ f).toReal`. -/
  completeSpace : CompleteSpace (RegionalSpace R ρ)

/-- Characterization of `IsRegionalNorm R ρ`. -/
theorem isRegionalNorm_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Submodule ℂ V} {ρ : V → ℝ≥0∞} :
    IsRegionalNorm R ρ ↔
      ∃ (_ : IsRegionalExtendedNorm R ρ), CompleteSpace (RegionalSpace R ρ) :=
  ⟨fun h ↦ ⟨h.toIsRegionalExtendedNorm, h.completeSpace⟩,
   fun ⟨hext, hcomp⟩ ↦ let _ : IsRegionalExtendedNorm R ρ := hext; { completeSpace := hcomp }⟩

/-- Every `RegionalSpace R ρ` of a regional norm is a Banach space. -/
instance RegionalSpace.instCompleteSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Submodule ℂ V} {ρ : V → ℝ≥0∞} [h : IsRegionalNorm R ρ] :
    CompleteSpace (RegionalSpace R ρ) := h.completeSpace

/-! #### Global extended norms, solid measurable-function norms, and `Lᵖ` spaces -/

/-- An **extended norm** on an entire `ℂ`-module `V` is an `ℝ≥0∞`-valued functional `ρ : V → ℝ≥0∞`
satisfying `ρ 0 = 0`, `ρ x = 0 → x = 0`, `ρ (c • x) = ‖c‖ₑ * ρ x`, and `ρ (x + y) ≤ ρ x + ρ y`. -/
class IsExtendedNorm {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : V → ℝ≥0∞) : Prop where
  /-- Vanishing at `0`. -/
  map_zero : ρ 0 = 0
  /-- Faithfulness on `V`. -/
  eq_zero_of_map_eq_zero : ∀ {x : V}, ρ x = 0 → x = 0
  /-- `ℂ`-homogeneity in `ℝ≥0∞`. -/
  map_smul : ∀ (c : ℂ) (x : V), ρ (c • x) = ‖c‖ₑ * ρ x
  /-- Triangle inequality in `ℝ≥0∞`. -/
  map_add_le : ∀ x y : V, ρ (x + y) ≤ ρ x + ρ y

@[simp, grind =] theorem isExtendedNorm_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : V → ℝ≥0∞} :
    IsExtendedNorm ρ ↔
      ρ 0 = 0 ∧ (∀ {x : V}, ρ x = 0 → x = 0) ∧
        (∀ (c : ℂ) (x : V), ρ (c • x) = ‖c‖ₑ * ρ x) ∧
        ∀ x y : V, ρ (x + y) ≤ ρ x + ρ y :=
  ⟨fun h ↦ ⟨h.map_zero, h.eq_zero_of_map_eq_zero, h.map_smul, h.map_add_le⟩,
   fun ⟨h0, heq, hsmul, hadd⟩ ↦ ⟨h0, heq, hsmul, hadd⟩⟩

/-- Every global extended norm on `V` restricts to a regional extended norm on any `R ≤ V`. -/
instance IsExtendedNorm.toIsRegionalExtendedNorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : V → ℝ≥0∞} [IsExtendedNorm ρ] (R : Submodule ℂ V) :
    IsRegionalExtendedNorm R ρ where
  map_zero := IsExtendedNorm.map_zero
  eq_zero_of_map_eq_zero _ h := IsExtendedNorm.eq_zero_of_map_eq_zero h
  map_smul c _ _ := IsExtendedNorm.map_smul c _
  map_add_le _ _ := IsExtendedNorm.map_add_le _ _

/-- A **solid measurable-function extended norm** on `α →ₘ[μ] ℂ` is an extended norm monotone under
`μ`-almost-everywhere pointwise modulus domination `(∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) → ρ f ≤ ρ g`. -/
class IsSolidMeasurableNorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ρ : (α →ₘ[μ] ℂ) → ℝ≥0∞) : Prop extends IsExtendedNorm ρ where
  /-- Pointwise `μ`-a.e. modulus domination implies norm domination. -/
  mono_ae_norm : ∀ {f g : α →ₘ[μ] ℂ}, (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) → ρ f ≤ ρ g

/-- Characterization of `IsSolidMeasurableNorm μ ρ`. -/
theorem isSolidMeasurableNorm_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : (α →ₘ[μ] ℂ) → ℝ≥0∞} :
    IsSolidMeasurableNorm μ ρ ↔
      IsExtendedNorm ρ ∧ ∀ {f g : α →ₘ[μ] ℂ}, (∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) → ρ f ≤ ρ g :=
  ⟨fun h ↦ ⟨h.toIsExtendedNorm, h.mono_ae_norm⟩,
   fun ⟨hext, hmono⟩ ↦ let _ : IsExtendedNorm ρ := hext; ⟨hmono⟩⟩

/-- Every solid measurable-function norm satisfies `ρ f = ρ g` whenever `‖f ·‖ =ᵐ[μ] ‖g ·‖`. -/
theorem IsSolidMeasurableNorm.congr_ae_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : (α →ₘ[μ] ℂ) → ℝ≥0∞} [IsSolidMeasurableNorm μ ρ] {f g : α →ₘ[μ] ℂ}
    (h : (fun x ↦ ‖f x‖) =ᵐ[μ] (fun x ↦ ‖g x‖)) : ρ f = ρ g :=
  le_antisymm (IsSolidMeasurableNorm.mono_ae_norm (μ := μ) (h.mono fun _ hx ↦ hx.le))
    (IsSolidMeasurableNorm.mono_ae_norm (μ := μ) (h.symm.mono fun _ hx ↦ hx.le))

/-- Pointwise modulus `|f|` of an equivalence class `f : α →ₘ[μ] ℂ`, valued in `α →ₘ[μ] ℂ`. -/
def aeEqFunAbs {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α →ₘ[μ] ℂ) : α →ₘ[μ] ℂ :=
  AEEqFun.comp (fun z : ℂ ↦ (‖z‖ : ℂ)) (Complex.continuous_ofReal.comp continuous_norm) f

/-- Definitional formula for `aeEqFunAbs`. -/
theorem aeEqFunAbs_def {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α →ₘ[μ] ℂ) :
    aeEqFunAbs f =
      AEEqFun.comp (fun z : ℂ ↦ (‖z‖ : ℂ)) (Complex.continuous_ofReal.comp continuous_norm) f := rfl

/-- Every solid measurable-function norm satisfies `ρ(|f|) = ρ(f)` (`ρ (aeEqFunAbs f) = ρ f`). -/
theorem IsSolidMeasurableNorm.apply_aeEqFunAbs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ρ : (α →ₘ[μ] ℂ) → ℝ≥0∞) [IsSolidMeasurableNorm μ ρ] (f : α →ₘ[μ] ℂ) :
    ρ (aeEqFunAbs f) = ρ f := by
  refine IsSolidMeasurableNorm.congr_ae_norm (μ := μ) ?_
  filter_upwards [AEEqFun.coeFn_comp (fun z : ℂ ↦ (‖z‖ : ℂ))
    (Complex.continuous_ofReal.comp continuous_norm) f] with x hx
  rw [aeEqFunAbs_def, hx, Function.comp_apply, Complex.norm_of_nonneg (norm_nonneg (f x))]

/-- For every `(α, μ)` and `1 ≤ p ≤ ∞`, `fun f : α →ₘ[μ] ℂ ↦ eLpNorm f p μ` is a solid
measurable-function norm. -/
instance instIsSolidMeasurableNormELpNorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsSolidMeasurableNorm μ (fun f : α →ₘ[μ] ℂ ↦ eLpNorm f p μ) where
  map_zero := by rw [eLpNorm_congr_ae AEEqFun.coeFn_zero, eLpNorm_zero]
  eq_zero_of_map_eq_zero {f} hf := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    exact AEEqFun.ext (((eLpNorm_eq_zero_iff hp0).mp hf).trans AEEqFun.coeFn_zero.symm)
  map_smul c f := by rw [eLpNorm_congr_ae (AEEqFun.coeFn_smul c f), eLpNorm_const_smul]
  map_add_le f g := (eLpNorm_congr_ae (AEEqFun.coeFn_add f g)).trans_le (eLpNorm_add_le Fact.out)
  mono_ae_norm {f _} h := eLpNorm_mono_ae f.aestronglyMeasurable h

/-- Canonical `ℂ`-linear isometric equivalence between
`RegionalSpace (⊤ : Submodule ℂ (α →ₘ[μ] ℂ)) (fun f ↦ eLpNorm f p μ)` and `Lp ℂ p μ`. -/
def aeEqFunLpRegionalEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    RegionalSpace (⊤ : Submodule ℂ (α →ₘ[μ] ℂ)) (fun f ↦ eLpNorm f p μ) ≃ₗᵢ[ℂ] Lp ℂ p μ where
  toFun f := ⟨f.val, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr f.apply_lt_top⟩
  invFun g := ⟨g.1, trivial, Lp.mem_Lp_iff_eLpNorm_lt_top.mp g.2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' c f := Subtype.ext (AEEqFun.ext
    ((AEEqFun.coeFn_smul c f.val).trans
      (Lp.coeFn_smul c (⟨f.val, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr f.apply_lt_top⟩ : Lp ℂ p μ)).symm))
  left_inv _ := RegionalSpace.ext rfl
  right_inv _ := Subtype.ext rfl
  norm_map' f := by
    change ‖(⟨f.val, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr f.apply_lt_top⟩ : Lp ℂ p μ)‖ =
      (eLpNorm f.val p μ).toReal
    rw [Lp.norm_def]

/-- Definitional action of `aeEqFunLpRegionalEquiv`. -/
theorem aeEqFunLpRegionalEquiv_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : RegionalSpace (⊤ : Submodule ℂ (α →ₘ[μ] ℂ)) (fun f ↦ eLpNorm f p μ)) :
    (aeEqFunLpRegionalEquiv μ p f : α →ₘ[μ] ℂ) = f.val := rfl

@[simp, grind =] theorem coe_aeEqFunLpRegionalEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : RegionalSpace (⊤ : Submodule ℂ (α →ₘ[μ] ℂ)) (fun f ↦ eLpNorm f p μ)) :
    (aeEqFunLpRegionalEquiv μ p f : α →ₘ[μ] ℂ) = f.val := rfl

@[simp, grind =] theorem val_aeEqFunLpRegionalEquiv_symm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℂ p μ) :
    ((aeEqFunLpRegionalEquiv μ p).symm g).val = (g : α →ₘ[μ] ℂ) := rfl

/-- For every `(α, μ)` and `1 ≤ p ≤ ∞`, `fun f : α →ₘ[μ] ℂ ↦ eLpNorm f p μ` satisfies
`IsRegionalNorm` on `⊤ : Submodule ℂ (α →ₘ[μ] ℂ)`. -/
instance instIsRegionalNormELpNorm {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    IsRegionalNorm (⊤ : Submodule ℂ (α →ₘ[μ] ℂ)) (fun f ↦ eLpNorm f p μ) where
  completeSpace := completeSpace_of_linearIsometryEquiv (aeEqFunLpRegionalEquiv μ p)

/-- Concrete linear isometry between the `Lᵖ` regional space on `EuclideanSpace ℝ (Fin d)` and
`Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))` (`1 ≤ p ≤ ∞`). -/
def lpRegionalEquiv (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    RegionalSpace (⊤ : Submodule ℂ (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
      (fun f ↦ eLpNorm f p volume) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aeEqFunLpRegionalEquiv (volume : Measure (EuclideanSpace ℝ (Fin d))) p

/-- Definitional identity for `lpRegionalEquiv`. -/
theorem lpRegionalEquiv_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpRegionalEquiv d p =
      aeEqFunLpRegionalEquiv (volume : Measure (EuclideanSpace ℝ (Fin d))) p := rfl

@[simp, grind =] theorem coe_lpRegionalEquiv (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : RegionalSpace (⊤ : Submodule ℂ (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
      (fun f ↦ eLpNorm f p volume)) :
    (lpRegionalEquiv d p f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) = f.val := rfl

@[simp, grind =] theorem val_lpRegionalEquiv_symm (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ((lpRegionalEquiv d p).symm g).val = (g : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) := rfl

/-- For every `d : ℕ` and `1 ≤ p ≤ ∞`, `fun f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ ↦
eLpNorm f p volume` is a regional norm on `⊤`. -/
theorem isRegionalNorm_eLpNorm (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsRegionalNorm (⊤ : Submodule ℂ (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))
      (fun f ↦ eLpNorm f p volume) :=
  inferInstance

end RegionalAndSolidNorms

/-! ### 5. Admissible tempered norms and inhomogeneous Besov spaces -/

section AdmissibleNorms

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **finiteness locus** `{u ∈ 𝓢'(E, ℂ) | ρ u < ∞}` of `ρ : 𝓢'(E, ℂ) → ℝ≥0∞`, packaged as a
structure carrying its own norm `(ρ u).toReal`. -/
@[ext]
structure AdmissibleSpace (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) where
  /-- Underlying tempered distribution. -/
  toDistr : 𝓢'(E, ℂ)
  /-- Finiteness of `ρ` on `toDistr`. -/
  apply_lt_top : ρ toDistr < ∞

namespace AdmissibleSpace

/-- Canonical bijection between `AdmissibleSpace ρ` and `{u : 𝓢'(E, ℂ) // ρ u < ∞}`. -/
def equivSubtype (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) :
    AdmissibleSpace ρ ≃ {u : 𝓢'(E, ℂ) // ρ u < ∞} where
  toFun u := ⟨u.toDistr, u.apply_lt_top⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) (u : AdmissibleSpace ρ) :
    equivSubtype ρ u = ⟨u.toDistr, u.apply_lt_top⟩ := rfl

@[simp, grind =] theorem equivSubtype_symm_apply (ρ : 𝓢'(E, ℂ) → ℝ≥0∞)
    (u : {u : 𝓢'(E, ℂ) // ρ u < ∞}) : (equivSubtype ρ).symm u = ⟨u.1, u.2⟩ := rfl

/-- Embedding of `AdmissibleSpace ρ` into `RegionalSpace (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ`. -/
def toRegionalTop (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) (u : AdmissibleSpace ρ) :
    RegionalSpace (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ :=
  ⟨u.toDistr, trivial, u.apply_lt_top⟩

section Normed

variable {ρ : 𝓢'(E, ℂ) → ℝ≥0∞} [IsExtendedNorm ρ]

/-- Zero element of `AdmissibleSpace ρ`. -/
instance instZero : Zero (AdmissibleSpace ρ) where
  zero := ⟨0, (0 : RegionalSpace (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ).apply_lt_top⟩
/-- Addition on `AdmissibleSpace ρ`. -/
instance instAdd : Add (AdmissibleSpace ρ) where
  add u v := ⟨u.toDistr + v.toDistr, (toRegionalTop ρ u + toRegionalTop ρ v).apply_lt_top⟩
/-- Negation on `AdmissibleSpace ρ`. -/
instance instNeg : Neg (AdmissibleSpace ρ) where
  neg u := ⟨-u.toDistr, (-toRegionalTop ρ u).apply_lt_top⟩
/-- Subtraction on `AdmissibleSpace ρ`. -/
instance instSub : Sub (AdmissibleSpace ρ) where
  sub u v := ⟨u.toDistr - v.toDistr, (toRegionalTop ρ u - toRegionalTop ρ v).apply_lt_top⟩
/-- Scalar multiplication by `ℂ` on `AdmissibleSpace ρ`. -/
instance instSMulComplex : SMul ℂ (AdmissibleSpace ρ) where
  smul c u := ⟨c • u.toDistr, (c • toRegionalTop ρ u).apply_lt_top⟩
/-- Scalar multiplication by `ℕ` on `AdmissibleSpace ρ`. -/
instance instSMulNat : SMul ℕ (AdmissibleSpace ρ) where smul n u := (n : ℂ) • u
/-- Scalar multiplication by `ℤ` on `AdmissibleSpace ρ`. -/
instance instSMulInt : SMul ℤ (AdmissibleSpace ρ) where smul n u := (n : ℂ) • u

@[simp, grind =] theorem toDistr_zero : (0 : AdmissibleSpace ρ).toDistr = 0 := rfl
@[simp, grind =] theorem toDistr_add (u v : AdmissibleSpace ρ) :
    (u + v).toDistr = u.toDistr + v.toDistr := rfl
@[simp, grind =] theorem toDistr_neg (u : AdmissibleSpace ρ) : (-u).toDistr = -u.toDistr := rfl
@[simp, grind =] theorem toDistr_sub (u v : AdmissibleSpace ρ) :
    (u - v).toDistr = u.toDistr - v.toDistr := rfl
@[simp, grind =] theorem toDistr_smul (c : ℂ) (u : AdmissibleSpace ρ) :
    (c • u).toDistr = c • u.toDistr := rfl
@[simp] theorem toDistr_nsmul (n : ℕ) (u : AdmissibleSpace ρ) : (n • u).toDistr = n • u.toDistr :=
  Nat.cast_smul_eq_nsmul ℂ n u.toDistr
@[simp] theorem toDistr_zsmul (n : ℤ) (u : AdmissibleSpace ρ) : (n • u).toDistr = n • u.toDistr :=
  Int.cast_smul_eq_zsmul ℂ n u.toDistr

/-- Additive commutative group structure on `AdmissibleSpace ρ`. -/
instance instAddCommGroup : AddCommGroup (AdmissibleSpace ρ) :=
  Function.Injective.addCommGroup toDistr (fun _ _ ↦ AdmissibleSpace.ext) toDistr_zero toDistr_add
    toDistr_neg toDistr_sub (fun u n ↦ toDistr_nsmul n u) fun u n ↦ toDistr_zsmul n u

/-- Complex vector space structure on `AdmissibleSpace ρ`. -/
instance instModuleComplex : Module ℂ (AdmissibleSpace ρ) :=
  Function.Injective.module ℂ (⟨⟨toDistr, toDistr_zero⟩, toDistr_add⟩ : AdmissibleSpace ρ →+ _)
    (fun _ _ ↦ AdmissibleSpace.ext) toDistr_smul

/-- Normed additive commutative group structure on `AdmissibleSpace ρ` with
`‖u‖ = (ρ u.toDistr).toReal`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AdmissibleSpace ρ) :=
  NormedAddCommGroup.induced (AdmissibleSpace ρ) (RegionalSpace (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ)
    (⟨⟨toRegionalTop ρ, rfl⟩, fun _ _ ↦ rfl⟩ :
      AdmissibleSpace ρ →+ RegionalSpace (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ)
    fun _ _ h ↦ AdmissibleSpace.ext (congrArg RegionalSpace.val h)

@[simp, grind =] theorem norm_def (u : AdmissibleSpace ρ) : ‖u‖ = (ρ u.toDistr).toReal := rfl

/-- Complex normed space structure on `AdmissibleSpace ρ`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (AdmissibleSpace ρ) where
  norm_smul_le c u := norm_smul_le c (toRegionalTop ρ u)

variable (ρ) in
/-- Forgetful `ℂ`-linear inclusion of `AdmissibleSpace ρ` into `𝓢'(E, ℂ)`. -/
def toDistrLM : AdmissibleSpace ρ →ₗ[ℂ] 𝓢'(E, ℂ) := ⟨⟨toDistr, toDistr_add⟩, toDistr_smul⟩

/-- Definitional action of `AdmissibleSpace.toDistrLM`. -/
theorem toDistrLM_def (u : AdmissibleSpace ρ) : toDistrLM ρ u = u.toDistr := rfl
@[simp, grind =] theorem toDistrLM_apply (u : AdmissibleSpace ρ) : toDistrLM ρ u = u.toDistr := rfl

variable (ρ) in
/-- Injectivity of `AdmissibleSpace.toDistrLM ρ`. -/
theorem toDistrLM_injective : Function.Injective (toDistrLM ρ) := fun _ _ ↦ AdmissibleSpace.ext

end Normed

end AdmissibleSpace

/-- Canonical `ℂ`-linear isometric equivalence between `AdmissibleSpace ρ` and `RegionalSpace ⊤ ρ`
on `𝓢'(E, ℂ)`. -/
def admissibleRegionalEquiv (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) [IsExtendedNorm ρ] :
    AdmissibleSpace ρ ≃ₗᵢ[ℂ] RegionalSpace (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ where
  toFun := AdmissibleSpace.toRegionalTop ρ
  invFun f := ⟨f.val, f.apply_lt_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem val_admissibleRegionalEquiv (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) [IsExtendedNorm ρ]
    (u : AdmissibleSpace ρ) : (admissibleRegionalEquiv ρ u).val = u.toDistr := rfl

@[simp, grind =] theorem toDistr_admissibleRegionalEquiv_symm (ρ : 𝓢'(E, ℂ) → ℝ≥0∞)
    [IsExtendedNorm ρ] (f : RegionalSpace (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ) :
    ((admissibleRegionalEquiv ρ).symm f).toDistr = f.val := rfl

/-- Triebel's **admissible norm** on `𝓢'(E, ℂ)`: an extended norm `ρ : 𝓢'(E, ℂ) → ℝ≥0∞` whose
finiteness locus `AdmissibleSpace ρ` with `‖u‖ = (ρ u).toReal` is a Banach space continuously
embedded into `𝓢'(E, ℂ)`. -/
class IsAdmissibleTemperedNorm (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) : Prop extends IsExtendedNorm ρ where
  /-- Completeness of `AdmissibleSpace ρ` under `‖u‖ = (ρ u).toReal`. -/
  completeSpace : CompleteSpace (AdmissibleSpace ρ)
  /-- Continuity of `AdmissibleSpace.toDistrLM ρ : AdmissibleSpace ρ →ₗ[ℂ] 𝓢'(E, ℂ)`. -/
  continuous_toDistr : Continuous (AdmissibleSpace.toDistrLM ρ)

/-- Characterization of `IsAdmissibleTemperedNorm ρ`. -/
theorem isAdmissibleTemperedNorm_iff {ρ : 𝓢'(E, ℂ) → ℝ≥0∞} :
    IsAdmissibleTemperedNorm ρ ↔
      ∃ (_ : IsExtendedNorm ρ),
        CompleteSpace (AdmissibleSpace ρ) ∧ Continuous (AdmissibleSpace.toDistrLM ρ) :=
  ⟨fun h ↦ ⟨h.toIsExtendedNorm, h.completeSpace, h.continuous_toDistr⟩,
   fun ⟨hext, hcomp, hcont⟩ ↦
     let _ : IsExtendedNorm ρ := hext
     { completeSpace := hcomp, continuous_toDistr := hcont }⟩

/-- Every `AdmissibleSpace ρ` of an admissible tempered norm is complete. -/
instance AdmissibleSpace.instCompleteSpace {ρ : 𝓢'(E, ℂ) → ℝ≥0∞}
    [h : IsAdmissibleTemperedNorm ρ] : CompleteSpace (AdmissibleSpace ρ) := h.completeSpace

/-- Every `AdmissibleSpace ρ` of an admissible tempered norm satisfies
`IsTemperedDistributionSpace` via `AdmissibleSpace.toDistrLM ρ`. -/
theorem AdmissibleSpace.isTemperedDistributionSpace {ρ : 𝓢'(E, ℂ) → ℝ≥0∞}
    [h : IsAdmissibleTemperedNorm ρ] :
    IsTemperedDistributionSpace (AdmissibleSpace.toDistrLM ρ) :=
  ⟨AdmissibleSpace.toDistrLM_injective ρ, h.continuous_toDistr⟩

/-- Bundled continuous `ℂ`-linear forgetful map `AdmissibleSpace ρ →L[ℂ] 𝓢'(E, ℂ)`. -/
def AdmissibleSpace.toDistrCLM (ρ : 𝓢'(E, ℂ) → ℝ≥0∞) [IsAdmissibleTemperedNorm ρ] :
    AdmissibleSpace ρ →L[ℂ] 𝓢'(E, ℂ) :=
  (AdmissibleSpace.isTemperedDistributionSpace (ρ := ρ)).toCLM

@[simp, grind =] theorem AdmissibleSpace.toDistrCLM_apply {ρ : 𝓢'(E, ℂ) → ℝ≥0∞}
    [IsAdmissibleTemperedNorm ρ] (u : AdmissibleSpace ρ) :
    AdmissibleSpace.toDistrCLM ρ u = u.toDistr := rfl

/-- Every admissible tempered norm on `𝓢'(E, ℂ)` is a regional norm on `⊤`. -/
theorem IsAdmissibleTemperedNorm.isRegionalNorm_top {ρ : 𝓢'(E, ℂ) → ℝ≥0∞}
    [IsAdmissibleTemperedNorm ρ] :
    IsRegionalNorm (⊤ : Submodule ℂ 𝓢'(E, ℂ)) ρ where
  completeSpace := completeSpace_of_linearIsometryEquiv (admissibleRegionalEquiv ρ).symm

end General

/-! #### Inhomogeneous Besov extended norm as an admissible tempered norm -/

section BesovAdmissibleInstantiation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended `Lᵖ` norm on `𝓢'(E, ℂ)` (`1 ≤ p ≤ ∞`), equal to `‖g‖ₑ` when `w` is represented by
`g ∈ Lᵖ(E; ℂ)` and `∞` otherwise. -/
def distrLpENorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : 𝓢'(E, ℂ)) : ℝ≥0∞ :=
  ⨅ (g : Lp ℂ p (volume : Measure E)) (_ : (g : 𝓢'(E, ℂ)) = w), ‖g‖ₑ

/-- Definitional formula for `distrLpENorm`. -/
theorem distrLpENorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : 𝓢'(E, ℂ)) :
    distrLpENorm p w = ⨅ (g : Lp ℂ p (volume : Measure E)) (_ : (g : 𝓢'(E, ℂ)) = w), ‖g‖ₑ := rfl

private theorem lp_eq_of_distr_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g₁ g₂ : Lp ℂ p (volume : Measure E)} (h : (g₁ : 𝓢'(E, ℂ)) = (g₂ : 𝓢'(E, ℂ))) : g₁ = g₂ :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot h

@[simp, grind =] theorem distrLpENorm_coe_lp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume : Measure E)) : distrLpENorm p (g : 𝓢'(E, ℂ)) = ‖g‖ₑ := by
  refine le_antisymm ?_ (le_iInf₂ fun g' hg' ↦ by rw [lp_eq_of_distr_eq hg'])
  exact (iInf_le (fun g' : Lp ℂ p (volume : Measure E) ↦
    ⨅ (_ : (g' : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))), ‖g'‖ₑ) g).trans (iInf_le _ rfl)

/-- `distrLpENorm p w < ∞` holds if and only if `w` is represented by a function in `Lᵖ(E; ℂ)`. -/
theorem distrLpENorm_lt_top_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : 𝓢'(E, ℂ)} :
    distrLpENorm p w < ∞ ↔ ∃ g : Lp ℂ p (volume : Measure E), (g : 𝓢'(E, ℂ)) = w := by
  refine ⟨fun hlt ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ distrLpENorm_coe_lp p g ▸ eNorm_lt_top⟩
  by_contra! hnone
  exact hlt.ne (by simp [distrLpENorm, hnone])

@[simp] theorem distrLpENorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    distrLpENorm p (0 : 𝓢'(E, ℂ)) = 0 := by
  rw [← Lp.toTemperedDistribution_zero (E := E) (F := ℂ) (μ := volume) (p := p),
    distrLpENorm_coe_lp, eNorm_zero]

private theorem distrLpENorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ) (w : 𝓢'(E, ℂ)) :
    distrLpENorm p (c • w) = ‖c‖ₑ * distrLpENorm p w := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hw : ∃ g : Lp ℂ p (volume : Measure E), (g : 𝓢'(E, ℂ)) = w
    · obtain ⟨g, rfl⟩ := hw
      rw [← Lp.toTemperedDistribution_smul, distrLpENorm_coe_lp, distrLpENorm_coe_lp, eNorm_smul]
    · have hcw : ¬ ∃ g' : Lp ℂ p (volume : Measure E), (g' : 𝓢'(E, ℂ)) = c • w := fun ⟨g', hg'⟩ ↦
        hw ⟨c⁻¹ • g', by rw [Lp.toTemperedDistribution_smul, hg', inv_smul_smul₀ hc]⟩
      rw [not_lt_top_iff.mp (mt distrLpENorm_lt_top_iff.mp hw),
        not_lt_top_iff.mp (mt distrLpENorm_lt_top_iff.mp hcw),
        ENNReal.mul_top (by simpa using hc)]

private theorem distrLpENorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (w₁ w₂ : 𝓢'(E, ℂ)) :
    distrLpENorm p (w₁ + w₂) ≤ distrLpENorm p w₁ + distrLpENorm p w₂ := by
  by_cases h1 : distrLpENorm p w₁ < ∞
  · by_cases h2 : distrLpENorm p w₂ < ∞
    · obtain ⟨g₁, rfl⟩ := distrLpENorm_lt_top_iff.mp h1
      obtain ⟨g₂, rfl⟩ := distrLpENorm_lt_top_iff.mp h2
      rw [← Lp.toTemperedDistribution_add, distrLpENorm_coe_lp, distrLpENorm_coe_lp,
        distrLpENorm_coe_lp]
      exact eNorm_add_le g₁ g₂
    · rw [not_lt_top_iff.mp h2, add_top]; exact le_top
  · rw [not_lt_top_iff.mp h1, top_add]; exact le_top

/-- The **inhomogeneous Besov extended norm** on all `u ∈ 𝓢'(E, ℂ)`, applying `eLpNorm · q .count`
to the weighted sequence `(2^{js} ‖Δⱼ u‖_p)_{j ≥ 0}` of dyadic block extended `Lᵖ` norms. -/
def besovENorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, ℂ)) : ℝ≥0∞ :=
  eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * j)) *
    distrLpENorm p (littlewoodPaleyBlock ℂ φ j u)) q Measure.count

/-- Definitional formula for `besovENorm`. -/
theorem besovENorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, ℂ)) :
    besovENorm φ s p q u =
      eLpNorm (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * j)) *
        distrLpENorm p (littlewoodPaleyBlock ℂ φ j u)) q Measure.count := rfl

private theorem eLpNorm_const_mul_count {q : ℝ≥0∞} (hq0 : q ≠ 0) (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    eLpNorm (fun j : ℕ ↦ c * f j) q Measure.count = c * eLpNorm f q Measure.count := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hqt : q = ∞
    · subst hqt
      simp only [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
        eLpNormEssSup_count, eNorm_eq_self]
      exact (ENNReal.mul_iSup c f).symm
    · have hqr0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
            (measurable_of_countable _).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
            (measurable_of_countable _).aestronglyMeasurable]
      simp only [eNorm_eq_self, lintegral_count]
      simp_rw [ENNReal.mul_rpow_of_nonneg c _ hqr0.le]
      rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hqr0.ne', ENNReal.rpow_one]

/-- `besovENorm φ s p q` (`1 ≤ p, q ≤ ∞`) is an extended norm on `𝓢'(E, ℂ)`. -/
instance instIsExtendedNormBesovENorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] : IsExtendedNorm (besovENorm φ s p q) where
  map_zero := by simp [besovENorm]
  eq_zero_of_map_eq_zero {u} hu := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    refine eq_of_forall_littlewoodPaleyBlock_eq φ fun j ↦ ?_
    let a : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal ((2 : ℝ) ^ (s * k)) * distrLpENorm p (littlewoodPaleyBlock ℂ φ k u)
    have hle : a j ≤ eLpNorm a q Measure.count := by
      simpa using eNorm_le_eLpNorm_count a j hq0
    have hj : a j ≤ 0 := hle.trans_eq hu
    have hw0 : ENNReal.ofReal ((2 : ℝ) ^ (s * j)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hblk0 : distrLpENorm p (littlewoodPaleyBlock ℂ φ j u) = 0 :=
      (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hj)).resolve_left hw0
    obtain ⟨g, hg⟩ := distrLpENorm_lt_top_iff.mp (hblk0.symm ▸ ENNReal.zero_lt_top)
    rw [← hg] at hblk0 ⊢
    rw [distrLpENorm_coe_lp, eNorm_eq_zero] at hblk0
    rw [hblk0, Lp.toTemperedDistribution_zero, map_zero]
  map_smul c u := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hfun : (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * j)) *
        distrLpENorm p (littlewoodPaleyBlock ℂ φ j (c • u))) =
        fun j : ℕ ↦ ‖c‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ (s * j)) *
          distrLpENorm p (littlewoodPaleyBlock ℂ φ j u)) :=
      funext fun j ↦ by rw [map_smul, distrLpENorm_smul, mul_left_comm]
    rw [besovENorm, hfun, eLpNorm_const_mul_count hq0, ← besovENorm]
  map_add_le u v := by
    refine (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun j ↦ ?_).trans
      (eLpNorm_add_le (p := q) Fact.out)
    simp only [eNorm_eq_self, Pi.add_apply, map_add, ← left_distrib]
    exact mul_le_mul_of_nonneg_left (distrLpENorm_add_le p _ _) zero_le

/-- On any `v ∈ TauCeti.BesovSpace ℂ φ s p q`, `besovENorm φ s p q v.toDistr = ‖v‖ₑ`. -/
@[simp, grind =] theorem besovENorm_toDistr (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (v : TauCeti.BesovSpace ℂ φ s p q) :
    besovENorm φ s p q v.toDistr = ‖v‖ₑ := by
  let b : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (s * j) * ‖v.block j‖
  have hb_nonneg : ∀ j : ℕ, 0 ≤ b j :=
    fun j ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _)
  have hseq : (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (s * j)) *
      distrLpENorm p (littlewoodPaleyBlock ℂ φ j v.toDistr)) =
      fun j : ℕ ↦ ENNReal.ofReal (b j) :=
    funext fun j ↦ by
      rw [← v.coe_block j, distrLpENorm_coe_lp, ← ofReal_norm, ENNReal.ofReal_mul (by positivity)]
  rw [besovENorm, hseq, ← ofReal_norm]
  by_cases hqt : q = ∞
  · subst hqt
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable, eLpNormEssSup_count,
      TauCeti.BesovSpace.norm_eq_ciSup]
    simp only [eNorm_eq_self]
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp (lp.memℓp v.weightedBlocks)
    have hbC : ∀ j : ℕ, b j ≤ C := fun j ↦
      (v.norm_weightedBlocks_apply j).symm.trans_le (hC ⟨j, rfl⟩)
    have hbdd : BddAbove (Set.range b) := ⟨C, by rintro _ ⟨j, rfl⟩; exact hbC j⟩
    refine le_antisymm (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)) ?_
    have hsup_ne : (⨆ j : ℕ, ENNReal.ofReal (b j)) ≠ ∞ :=
      ((iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (hbC j)).trans_lt ENNReal.ofReal_lt_top).ne
    rw [ENNReal.ofReal_le_iff_le_toReal hsup_ne]
    exact ciSup_le fun j ↦ by
      simpa [ENNReal.toReal_ofReal (hb_nonneg j)] using
        ENNReal.toReal_mono hsup_ne (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (b k)) j)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hqr0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
          (measurable_of_countable _).aestronglyMeasurable,
        lintegral_count, TauCeti.BesovSpace.norm_eq_tsum_rpow hqt]
    simp only [eNorm_eq_self]
    have hsum : Summable (fun j : ℕ ↦ (b j) ^ q.toReal) := by
      simpa [b, TauCeti.BesovSpace.norm_weightedBlocks_apply] using
        (lp.memℓp v.weightedBlocks).summable hqr0
    have htsum_nn : 0 ≤ ∑' j : ℕ, (b j) ^ q.toReal :=
      tsum_nonneg fun j ↦ Real.rpow_nonneg (hb_nonneg j) _
    change (∑' j : ℕ, ENNReal.ofReal (b j) ^ q.toReal) ^ (1 / q.toReal) =
      ENNReal.ofReal ((∑' j : ℕ, (b j) ^ q.toReal) ^ (1 / q.toReal))
    rw [← ENNReal.ofReal_rpow_of_nonneg htsum_nn (one_div_nonneg.mpr hqr0.le),
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg (hb_nonneg j) _) hsum]
    exact congrArg (· ^ (1 / q.toReal))
      (tsum_congr fun j ↦ ENNReal.ofReal_rpow_of_nonneg (hb_nonneg j) hqr0.le)

/-- Finiteness of `besovENorm φ s p q u` characterizes `u.MemBesov φ s p q`. -/
theorem besovENorm_lt_top_iff (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, ℂ)} :
    besovENorm φ s p q u < ∞ ↔ u.MemBesov φ s p q := by
  constructor
  · intro hlt
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    let a : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal ((2 : ℝ) ^ (s * k)) * distrLpENorm p (littlewoodPaleyBlock ℂ φ k u)
    have hblk : ∀ j : ℕ, ∃ g : Lp ℂ p (volume : Measure E),
        littlewoodPaleyBlock ℂ φ j u = (g : 𝓢'(E, ℂ)) := fun j ↦ by
      have hle : a j ≤ eLpNorm a q Measure.count := by
        simpa using eNorm_le_eLpNorm_count a j hq0
      have hj : a j < ∞ := hle.trans_lt hlt
      have hw0 : ENNReal.ofReal ((2 : ℝ) ^ (s * j)) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
      have hblt : distrLpENorm p (littlewoodPaleyBlock ℂ φ j u) < ∞ := by
        by_contra hge
        have htop : a j = ∞ := by dsimp [a]; rw [not_lt_top_iff.mp hge, ENNReal.mul_top hw0]
        exact hj.ne htop
      obtain ⟨g, hg⟩ := distrLpENorm_lt_top_iff.mp hblt
      exact ⟨g, hg.symm⟩
    choose f hf using hblk
    refine memBesov_iff.mpr ⟨f, hf, ?_⟩
    let b : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (s * j) * ‖f j‖
    have hb_nn : ∀ j : ℕ, 0 ≤ b j :=
      fun j ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _)
    have hseq : a = fun j : ℕ ↦ ENNReal.ofReal (b j) := funext fun j ↦ by
      dsimp [a, b]
      rw [hf j, distrLpENorm_coe_lp, ← ofReal_norm, ENNReal.ofReal_mul (by positivity)]
    change eLpNorm a q Measure.count < ∞ at hlt
    rw [hseq] at hlt
    by_cases hqt : q = ∞
    · subst hqt
      rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
        eLpNormEssSup_count] at hlt
      refine memℓp_infty ⟨(⨆ j : ℕ, ENNReal.ofReal (b j)).toReal, ?_⟩
      rintro _ ⟨j, rfl⟩
      change ‖b j‖ ≤ (⨆ k : ℕ, ENNReal.ofReal (b k)).toReal
      rw [Real.norm_of_nonneg (hb_nn j)]
      simpa [ENNReal.toReal_ofReal (hb_nn j)] using
        ENNReal.toReal_mono (by simpa using hlt.ne)
          (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (b k)) j)
    · have hqr0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
            (measurable_of_countable _).aestronglyMeasurable, lintegral_count] at hlt
      simp only [eNorm_eq_self] at hlt
      have htsum_lt : ∑' j : ℕ, (ENNReal.ofReal (b j)) ^ q.toReal < ∞ := by
        by_contra htop
        rw [not_lt_top_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
        exact lt_irrefl _ hlt
      refine (memℓp_gen_iff hqr0).mpr ((ENNReal.summable_toReal htsum_lt.ne).congr fun j ↦ ?_)
      change (ENNReal.ofReal (b j) ^ q.toReal).toReal = ‖b j‖ ^ q.toReal
      rw [ENNReal.ofReal_rpow_of_nonneg (hb_nn j) hqr0.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (hb_nn j) _), Real.norm_of_nonneg (hb_nn j)]
  · intro hu
    rw [← hu.toDistr_toBesovSpace, besovENorm_toDistr]
    exact eNorm_lt_top

/-- Canonical `ℂ`-linear isometric equivalence between `AdmissibleSpace (besovENorm φ s p q)` and
`TauCeti.BesovSpace ℂ φ s p q`. -/
def besovAdmissibleEquiv (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    AdmissibleSpace (besovENorm φ s p q) ≃ₗᵢ[ℂ] TauCeti.BesovSpace ℂ φ s p q where
  toFun u := ((besovENorm_lt_top_iff φ s p q).mp u.apply_lt_top).toBesovSpace
  invFun v := ⟨v.toDistr, by rw [besovENorm_toDistr]; exact eNorm_lt_top⟩
  map_add' _ _ := TauCeti.BesovSpace.ext (by simp)
  map_smul' _ _ := TauCeti.BesovSpace.ext (by simp)
  left_inv _ := AdmissibleSpace.ext (by simp)
  right_inv _ := TauCeti.BesovSpace.ext (by simp)
  norm_map' u := by
    change ‖((besovENorm_lt_top_iff φ s p q).mp u.apply_lt_top).toBesovSpace‖ = ‖u‖
    set v : TauCeti.BesovSpace ℂ φ s p q :=
      ((besovENorm_lt_top_iff φ s p q).mp u.apply_lt_top).toBesovSpace
    have hv : v.toDistr = u.toDistr := MemBesov.toDistr_toBesovSpace _
    rw [AdmissibleSpace.norm_def, ← hv, besovENorm_toDistr, toReal_eNorm]

/-- Definitional action of `besovAdmissibleEquiv`. -/
theorem besovAdmissibleEquiv_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : AdmissibleSpace (besovENorm φ s p q)) :
    besovAdmissibleEquiv φ s p q u =
      ((besovENorm_lt_top_iff φ s p q).mp u.apply_lt_top).toBesovSpace := rfl

@[simp, grind =] theorem toDistr_besovAdmissibleEquiv (φ : ContDiffBump (0 : E)) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : AdmissibleSpace (besovENorm φ s p q)) :
    (besovAdmissibleEquiv φ s p q u).toDistr = u.toDistr :=
  MemBesov.toDistr_toBesovSpace _

@[simp, grind =] theorem toDistr_besovAdmissibleEquiv_symm (φ : ContDiffBump (0 : E)) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (v : TauCeti.BesovSpace ℂ φ s p q) :
    ((besovAdmissibleEquiv φ s p q).symm v).toDistr = v.toDistr := rfl

/-- `besovENorm φ s p q` (`1 ≤ p, q ≤ ∞`) is an admissible tempered norm on `𝓢'(E, ℂ)`. -/
instance instIsAdmissibleTemperedNormBesovENorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] : IsAdmissibleTemperedNorm (besovENorm φ s p q) where
  completeSpace := completeSpace_of_linearIsometryEquiv (besovAdmissibleEquiv φ s p q)
  continuous_toDistr := by
    have heq : ⇑(AdmissibleSpace.toDistrLM (besovENorm φ s p q)) =
        ⇑(TauCeti.BesovSpace.toDistrCLM ℂ φ s p q) ∘ ⇑(besovAdmissibleEquiv φ s p q) :=
      funext fun u ↦ by simp
    rw [heq]
    exact (TauCeti.BesovSpace.toDistrCLM ℂ φ s p q).continuous.comp
      (besovAdmissibleEquiv φ s p q).continuous

/-- Concrete specialization on `EuclideanSpace ℝ (Fin d)`: for every `d : ℕ`, bump `φ`, `s : ℝ`,
and `1 ≤ p, q ≤ ∞`, `besovENorm φ s p q` satisfies `IsAdmissibleTemperedNorm`. -/
theorem isAdmissibleTemperedNorm_besovENorm (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsAdmissibleTemperedNorm (besovENorm φ s p q) :=
  inferInstance

end BesovAdmissibleInstantiation

end AdmissibleNorms

/-! ### 6. Domestic norms and the `C₀(ℝᵈ)` versus `L^∞(ℝᵈ)` example -/

section DomesticNorms

/-- Two real-valued functionals `n₁, n₂ : A → ℝ` are **domestic** (equivalent) if there exist
`C₁ > 0` and `C₂ > 0` such that `C₁ * n₁ x ≤ n₂ x ≤ C₂ * n₁ x` for every `x : A`. -/
def AreDomesticNorms {A : Type*} (n₁ n₂ : A → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ x : A, C₁ * n₁ x ≤ n₂ x ∧ n₂ x ≤ C₂ * n₁ x

/-- Definitional unfolding of `AreDomesticNorms`. -/
theorem areDomesticNorms_def {A : Type*} (n₁ n₂ : A → ℝ) :
    AreDomesticNorms n₁ n₂ =
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ x : A, C₁ * n₁ x ≤ n₂ x ∧ n₂ x ≤ C₂ * n₁ x) := rfl

@[simp, grind =] theorem areDomesticNorms_iff {A : Type*} {n₁ n₂ : A → ℝ} :
    AreDomesticNorms n₁ n₂ ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ x : A, C₁ * n₁ x ≤ n₂ x ∧ n₂ x ≤ C₂ * n₁ x := Iff.rfl

/-- Reflexivity of `AreDomesticNorms`. -/
theorem AreDomesticNorms.refl {A : Type*} (n : A → ℝ) : AreDomesticNorms n n :=
  ⟨1, one_pos, 1, one_pos, fun x ↦ ⟨(one_mul (n x)).le, (one_mul (n x)).symm.le⟩⟩

/-- Symmetry of `AreDomesticNorms`. -/
theorem AreDomesticNorms.symm {A : Type*} {n₁ n₂ : A → ℝ} (h : AreDomesticNorms n₁ n₂) :
    AreDomesticNorms n₂ n₁ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := h
  exact ⟨C₂⁻¹, inv_pos.mpr hC₂, C₁⁻¹, inv_pos.mpr hC₁,
    fun x ↦ ⟨(inv_mul_le_iff₀ hC₂).mpr (hbound x).2, (le_inv_mul_iff₀ hC₁).mpr (hbound x).1⟩⟩

/-- Transitivity of `AreDomesticNorms`. -/
theorem AreDomesticNorms.trans {A : Type*} {n₁ n₂ n₃ : A → ℝ}
    (h₁₂ : AreDomesticNorms n₁ n₂) (h₂₃ : AreDomesticNorms n₂ n₃) :
    AreDomesticNorms n₁ n₃ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hb₁₂⟩ := h₁₂
  obtain ⟨D₁, hD₁, D₂, hD₂, hb₂₃⟩ := h₂₃
  refine ⟨D₁ * C₁, mul_pos hD₁ hC₁, D₂ * C₂, mul_pos hD₂ hC₂, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (mul_assoc D₁ C₁ (n₁ x)).trans_le
      ((mul_le_mul_of_nonneg_left (hb₁₂ x).1 hD₁.le).trans (hb₂₃ x).1)
  · exact (hb₂₃ x).2.trans
      ((mul_le_mul_of_nonneg_left (hb₁₂ x).2 hD₂.le).trans_eq (mul_assoc D₂ C₂ (n₁ x)).symm)

/-- `AreDomesticNorms` is an equivalence relation on `A → ℝ`. -/
theorem equivalence_areDomesticNorms (A : Type*) : Equivalence (@AreDomesticNorms A) :=
  ⟨AreDomesticNorms.refl, AreDomesticNorms.symm, AreDomesticNorms.trans⟩

/-- On `TauCeti.BesovSpace ℂ φ s p q`, the Besov norm built from `φ` and the Besov norm pulled back
from any second Littlewood–Paley bump `φ'` via `TauCeti.BesovSpace.bumpEquiv` are domestic. -/
theorem areDomesticNorms_besov_bumpEquiv (d : ℕ)
    (φ φ' : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    AreDomesticNorms
      (fun u : TauCeti.BesovSpace ℂ φ s p q ↦ ‖u‖)
      (fun u : TauCeti.BesovSpace ℂ φ s p q ↦ ‖TauCeti.BesovSpace.bumpEquiv ℂ φ φ' s p q u‖) := by
  let e := TauCeti.BesovSpace.bumpEquiv ℂ φ φ' s p q
  let M₁ : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  let M₂ : ℝ := max ‖e.toContinuousLinearMap‖ 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨M₁⁻¹, inv_pos.mpr hM₁, M₂, hM₂, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hM₁]
    calc ‖u‖ = ‖e.symm.toContinuousLinearMap (e u)‖ := by
            change ‖u‖ = ‖e.symm (e u)‖; rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e u‖ := e.symm.toContinuousLinearMap.le_opNorm (e u)
      _ ≤ M₁ * ‖e u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact (e.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-! #### `C₀(ℝᵈ)` as a closed subspace of `L^∞(ℝᵈ)` and the constant-`1` counterexample -/

/-- Canonical `ℂ`-linear isometric embedding of `C₀(EuclideanSpace ℝ (Fin d), ℂ)` (with the
supremum norm) into `Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))`. -/
def c0ToLpInftyLI (d : ℕ) :
    C₀(EuclideanSpace ℝ (Fin d), ℂ) →ₗᵢ[ℂ]
      Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun f := BoundedContinuousFunction.toLpTop (volume : Measure (EuclideanSpace ℝ (Fin d))) ℂ
    f.toBCF
  map_add' f g := by
    have hadd : (f + g).toBCF = f.toBCF + g.toBCF := BoundedContinuousFunction.ext fun _ ↦ rfl
    rw [hadd, map_add]
  map_smul' c f := by
    have hsmul : (c • f).toBCF = c • f.toBCF := BoundedContinuousFunction.ext fun _ ↦ rfl
    rw [hsmul, map_smul]; rfl
  norm_map' f := by
    change ‖BoundedContinuousFunction.toLpTop (volume : Measure (EuclideanSpace ℝ (Fin d))) ℂ
      f.toBCF‖ = ‖f‖
    rw [BoundedContinuousFunction.norm_toLpTop, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]

/-- Definitional action of `c0ToLpInftyLI` via `BoundedContinuousFunction.toLpTop` and `toBCF`. -/
theorem c0ToLpInftyLI_def (d : ℕ) (f : C₀(EuclideanSpace ℝ (Fin d), ℂ)) :
    c0ToLpInftyLI d f =
      BoundedContinuousFunction.toLpTop (volume : Measure (EuclideanSpace ℝ (Fin d))) ℂ
        f.toBCF := rfl

/-- `c0ToLpInftyLI d f` agrees almost everywhere with `f`. -/
theorem coeFn_c0ToLpInftyLI (d : ℕ) (f : C₀(EuclideanSpace ℝ (Fin d), ℂ)) :
    (c0ToLpInftyLI d f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] f :=
  BoundedContinuousFunction.coeFn_toLpTop (volume : Measure (EuclideanSpace ℝ (Fin d))) f.toBCF

theorem norm_c0ToLpInftyLI (d : ℕ) (f : C₀(EuclideanSpace ℝ (Fin d), ℂ)) :
    ‖c0ToLpInftyLI d f‖ = ‖f‖ := (c0ToLpInftyLI d).norm_map f

/-- The range of `c0ToLpInftyLI d` is a closed subset of `L^∞(ℝᵈ)`. -/
theorem isClosed_range_c0ToLpInftyLI (d : ℕ) : IsClosed (Set.range (c0ToLpInftyLI d)) :=
  (c0ToLpInftyLI d).isometry.isUniformInducing.isComplete_range.isClosed

/-- Continuity of the constant function `1 : EuclideanSpace ℝ (Fin d) → ℂ`. -/
theorem continuous_const_one_euclideanSpace (d : ℕ) :
    Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) := continuous_const

/-- The `L^∞` extended norm of `fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)` equals `1`. -/
@[simp] theorem eLpNorm_const_one_infty_euclideanSpace (d : ℕ) :
    eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∞
      (volume : Measure (EuclideanSpace ℝ (Fin d))) = 1 := by
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 := fun h0 ↦ by
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ :=
      IsOpen.measure_pos volume isOpen_univ Set.univ_nonempty
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  rw [eLpNorm_const (1 : ℂ) (by simp) hvol_ne]; simp

/-- For `d ≥ 1` (`[NeZero d]`), the constant function `1 : EuclideanSpace ℝ (Fin d) → ℂ` does not
vanish at infinity along `cocompact (EuclideanSpace ℝ (Fin d))`. -/
theorem not_tendsto_const_one_cocompact_euclideanSpace (d : ℕ) [NeZero d] :
    ¬ Tendsto (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ))
        (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have : NoncompactSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
  exact fun htend ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- For `d ≥ 1` (`[NeZero d]`), the `L^∞` class of the constant function `1` on
`EuclideanSpace ℝ (Fin d)` has no representative in `C₀(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem const_one_toLp_not_mem_range_c0ToLpInftyLI (d : ℕ) [NeZero d] :
    (memLp_top_const (1 : ℂ)).toLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∉
      Set.range (c0ToLpInftyLI d) := by
  rintro ⟨f, hf⟩
  have hae : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ) :=
    (coeFn_c0ToLpInftyLI d f).symm.trans (hf ▸ (memLp_top_const (1 : ℂ)).coeFn_toLp)
  have heq : (f : EuclideanSpace ℝ (Fin d) → ℂ) = fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ) :=
    (f.continuous.ae_eq_iff_eq volume continuous_const).mp hae
  have hzero : Tendsto (f : EuclideanSpace ℝ (Fin d) → ℂ)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    ZeroAtInftyContinuousMapClass.zero_at_infty f
  rw [heq] at hzero
  exact not_tendsto_const_one_cocompact_euclideanSpace d hzero

/-- Combined illustration for `C₀(ℝᵈ)` versus `L^∞(ℝᵈ)` (`d ≥ 1`): `C₀(ℝᵈ, ℂ)` embeds isometrically
as a closed subspace of `L^∞(ℝᵈ, ℂ)` with the `sup`-norm, while the constant function `1` is
continuous with `L^∞` norm `1 < ∞`, yet fails to vanish at infinity and lies outside the image of
`C₀(ℝᵈ, ℂ)` in `L^∞(ℝᵈ, ℂ)`. -/
theorem const_one_bounded_continuous_not_c0_euclideanSpace (d : ℕ) [NeZero d] :
    IsClosed (Set.range (c0ToLpInftyLI d)) ∧
      Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∧
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∞
        (volume : Measure (EuclideanSpace ℝ (Fin d))) = 1 ∧
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∞
        (volume : Measure (EuclideanSpace ℝ (Fin d))) < ∞ ∧
      ¬ Tendsto (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ))
          (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) ∧
      (memLp_top_const (1 : ℂ)).toLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∉
        Set.range (c0ToLpInftyLI d) :=
  ⟨isClosed_range_c0ToLpInftyLI d, continuous_const_one_euclideanSpace d,
   eLpNorm_const_one_infty_euclideanSpace d,
   by rw [eLpNorm_const_one_infty_euclideanSpace]; exact ENNReal.one_lt_top,
   not_tendsto_const_one_cocompact_euclideanSpace d,
   const_one_toLp_not_mem_range_c0ToLpInftyLI d⟩

end DomesticNorms

end Papers.arxiv_2410_04437
