module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxConsequences
public import Papers.arxiv_2410_09214.ExtendedLocalization
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Extended Cauchy Fluxes and Global-to-Boundary Equivalence Theorem

This module formalizes the second half of Section 10.2 — Equation (10.9), Definition 10.6, and
Theorem 10.7 (`\label{eq:extended_globalrecovery}`, `\label{eq:extended_localrecovery}`,
`main.tex` lines 4650–4728) — of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres,
*Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Equation (10.9) (`main.tex` lines 4651–4654)**: `extendedAdaptedOpenClass`,
  `mem_extendedAdaptedOpenClass`, `mem_extendedAdaptedOpenClass_iff_collarLimInf`,
  `mem_extendedAdaptedOpenClass_iff_global`, `adaptedOpenClass_subset_extendedAdaptedOpenClass`,
  `extendedAdaptedOpenClass_antitone`, `extendedAdaptedOpenClass_smul`,
  `inter_mem_extendedAdaptedOpenClass`.
- **Definition 10.6 (`main.tex` lines 4656–4662)**: `IsExtendedCauchyFlux`,
  `IsExtendedCauchyFlux.isCauchyFlux`, `existsUnique_extendedDomainCauchyFluxMeasure`,
  `extendedDomainCauchyFluxMeasure`, `extendedDomainCauchyFluxMeasure_eq_cauchyFluxMeasure`,
  `extendedDomainCauchyFluxMeasure_restrict_open_eq`,
  `IsExtendedCauchyFluxLiteralInteriorLoc`,
  `exists_two_literal_extendedCauchyFluxes_same_cauchyFlux_dim_two`.
- **Extended normal-trace Cauchy flux & sufficiency (`main.tex` lines 4679–4680, 4722–4724)**:
  `existsUnique_hasExtendedNormalTraceMeasure_of_collarLimInf_lt_top`,
  `existsUnique_hasExtendedNormalTraceMeasure_of_mem_extendedAdaptedOpenClass`,
  `variation_le_of_hasExtendedNormalTraceMeasure_of_isCollarWeakStarLimit`,
  `extendedNormalTraceCauchyFlux`, `isExtendedCauchyFlux_extendedNormalTraceCauchyFlux`,
  `extendedDomainCauchyFluxMeasure_extendedNormalTraceCauchyFlux`.
- **Theorem 10.7 (`\label{eq:extended_globalrecovery}`, `\label{eq:extended_localrecovery}`,
  `main.tex` lines 4664–4728)**: `exists_goodCubeUnion_exhaustion_of_subset`,
  `ae_parallelSet_extendedCauchyFlux_tendsto_exhaustion`,
  `extendedDomainCauchyFluxMeasure_eq_extendedNormalTraceMeasure`,
  `local_recovery_extendedCauchyFlux`,
  `existsUnique_representing_divMeasureField_of_isExtendedCauchyFlux`,
  `existsUnique_extension_isCauchyFlux_to_isExtendedCauchyFlux`.

## Formalization notes

- **Localization open sets in Definition 10.6 (`main.tex` lines 4656–4662 vs. lines 2370, 4630,
  4718)**: Definition 10.6 states that properties (i)–(iii) of Definition 6.4 hold with
  $\mathcal{O}_\mu$ replaced by $\overline{\mathcal{O}}_\mu$. In Definition 6.4(ii) (`main.tex`
  line 2370), the localization open set is restricted to $A \subset \Omega$; when $U \in
  \overline{\mathcal{O}}_\mu$ reaches $\partial\Omega$ (e.g. $U = \Omega = (0, 1)^2 \subset
  \mathbb{R}^2$), $A \cap \partial\Omega = \emptyset$ for every open $A \subset \Omega$, so literal
  $A \subset \Omega$ localization fails to constrain $\mathcal{F}_\Omega$ on $\partial\Omega$,
  refuting both local recovery (10.11) and unique extension in Theorem 10.7
  (`exists_two_literal_extendedCauchyFluxes_same_cauchyFlux_dim_two`). Requiring localization for
  open $A \subseteq \mathbb{R}^n$ (matching Theorem 10.5 `main.tex:4630` and Theorem 10.7's proof
  `main.tex:4718`) makes all claims of Theorem 10.7 hold verbatim (`IsExtendedCauchyFlux`).
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Extended adapted open-set class $\overline{\mathcal{O}}_\mu$ and Definition 10.6 -/

section ExtendedCauchyFluxDefs

variable {n : ℕ}

/-- **Equation (10.9) (`main.tex` lines 4651–4654)**: the extended adapted open-set class
$\overline{\mathcal{O}}_\mu = \{U \subseteq \Omega \text{ open} :
\liminf_{\varepsilon \to 0^+} \varepsilon^{-1}
\mu(U \setminus \overline{U^\varepsilon}) < \infty\}$.
-/
def extendedAdaptedOpenClass (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    Set (Set (Euc (Fin n))) :=
  {U | IsOpen U ∧ U ⊆ Ω ∧ collarLimInf (μ.restrict Ω) U < ⊤}

theorem extendedAdaptedOpenClass_def (Ω : Set (Euc (Fin n))) (μ : Measure (Euc (Fin n))) :
    extendedAdaptedOpenClass Ω μ =
      {U | IsOpen U ∧ U ⊆ Ω ∧ collarLimInf (μ.restrict Ω) U < ⊤} := (rfl)

@[grind =] theorem mem_extendedAdaptedOpenClass {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ extendedAdaptedOpenClass Ω μ ↔
      IsOpen U ∧ U ⊆ Ω ∧ collarLimInf (μ.restrict Ω) U < ⊤ := Iff.rfl

theorem mem_extendedAdaptedOpenClass_iff_collarLimInf {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ extendedAdaptedOpenClass Ω μ ↔ IsOpen U ∧ U ⊆ Ω ∧ collarLimInf μ U < ⊤ := by
  rw [mem_extendedAdaptedOpenClass]
  exact and_congr_right fun _ ↦ and_congr_right fun hUΩ ↦ by
    rw [collarLimInf_restrict_eq_self μ hUΩ]

@[grind =] theorem mem_extendedAdaptedOpenClass_iff_global {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ extendedAdaptedOpenClass Ω μ ↔ U ⊆ Ω ∧ U ∈ globalAdaptedOpenClass Ω μ := by
  simp [mem_extendedAdaptedOpenClass, mem_globalAdaptedOpenClass, and_left_comm]

theorem mem_extendedAdaptedOpenClass_iff_global_univ {Ω U : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} :
    U ∈ extendedAdaptedOpenClass Ω μ ↔ U ⊆ Ω ∧ U ∈ globalAdaptedOpenClass univ μ := by
  rw [mem_extendedAdaptedOpenClass_iff_collarLimInf, mem_globalAdaptedOpenClass,
    Measure.restrict_univ]
  tauto

theorem adaptedOpenClass_subset_extendedAdaptedOpenClass (Ω : Set (Euc (Fin n)))
    (μ : Measure (Euc (Fin n))) :
    adaptedOpenClass Ω μ ⊆ extendedAdaptedOpenClass Ω μ := fun _ hU ↦ by
  rw [mem_adaptedOpenClass_iff_global] at hU
  exact mem_extendedAdaptedOpenClass_iff_global.mpr ⟨hU.1.subset, hU.2⟩

theorem extendedAdaptedOpenClass_antitone (Ω : Set (Euc (Fin n)))
    {μ₁ μ₂ : Measure (Euc (Fin n))} (hμ : μ₁ ≤ μ₂) :
    extendedAdaptedOpenClass Ω μ₂ ⊆ extendedAdaptedOpenClass Ω μ₁ := fun _ hU ↦ by
  rw [mem_extendedAdaptedOpenClass_iff_global] at hU ⊢
  exact ⟨hU.1, globalAdaptedOpenClass_antitone Ω hμ hU.2⟩

theorem extendedAdaptedOpenClass_smul (Ω : Set (Euc (Fin n))) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) (μ : Measure (Euc (Fin n))) :
    extendedAdaptedOpenClass Ω (c • μ) = extendedAdaptedOpenClass Ω μ := by
  ext U
  simp only [mem_extendedAdaptedOpenClass_iff_global, globalAdaptedOpenClass_smul Ω hc₀ hc_top μ]

theorem inter_mem_extendedAdaptedOpenClass {Ω U₁ U₂ : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (h₁ : U₁ ∈ extendedAdaptedOpenClass Ω μ)
    (h₂ : U₂ ∈ globalStrongAdaptedOpenClass Ω μ) :
    U₁ ∩ U₂ ∈ extendedAdaptedOpenClass Ω μ := by
  rw [mem_extendedAdaptedOpenClass_iff_global] at h₁ ⊢
  exact ⟨inter_subset_left.trans h₁.1, inter_mem_globalAdaptedOpenClass h₁.2 h₂⟩

/-- **Definition 10.6 (`main.tex` lines 4656–4662)**: an *extended Cauchy flux* in $\Omega$ is a
mapping $\mathcal{F}$ on pairs $(U, S)$ with open $U \subseteq \Omega$ and Borel $S \subseteq
\partial U$ satisfying the balance law $\mathcal{F}_U(\partial U) = \sigma(U)$ for all open
$U \subseteq \Omega$ together with finite additivity, open-set localization on $\mathbb{R}^n$, and
collar weak-* upper bounds on $\overline{\mathcal{O}}_\mu$. -/
def IsExtendedCauchyFlux (Ω : Set (Euc (Fin n))) (σ : SignM n) (μ : Measure (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) : Prop :=
  IsOpen Ω ∧ IsConcentratedOn σ Ω ∧ IsMeasureConcentratedOn μ Ω ∧ IsFiniteMeasure μ ∧
  (∀ U, IsOpen U → U ⊆ Ω → ℱ U (frontier U) = σ U) ∧
  (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ S T, MeasurableSet S → MeasurableSet T →
    S ⊆ frontier U → T ⊆ frontier U → Disjoint S T → ℱ U (S ∪ T) = ℱ U S + ℱ U T) ∧
  (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ V ∈ extendedAdaptedOpenClass Ω μ,
    ∀ A, IsOpen A → A ∩ U = A ∩ V → ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V)) ∧
  (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ ν, IsCollarWeakStarLimit univ μ U ν →
    ∀ S, MeasurableSet S → S ⊆ frontier U → |ℱ U S| ≤ ν.real S)

theorem isExtendedCauchyFlux_def (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) :
    IsExtendedCauchyFlux Ω σ μ ℱ =
      (IsOpen Ω ∧ IsConcentratedOn σ Ω ∧ IsMeasureConcentratedOn μ Ω ∧ IsFiniteMeasure μ ∧
        (∀ U, IsOpen U → U ⊆ Ω → ℱ U (frontier U) = σ U) ∧
        (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ S T, MeasurableSet S → MeasurableSet T →
          S ⊆ frontier U → T ⊆ frontier U → Disjoint S T → ℱ U (S ∪ T) = ℱ U S + ℱ U T) ∧
        (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ V ∈ extendedAdaptedOpenClass Ω μ,
          ∀ A, IsOpen A → A ∩ U = A ∩ V → ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V)) ∧
        (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ ν, IsCollarWeakStarLimit univ μ U ν →
          ∀ S, MeasurableSet S → S ⊆ frontier U → |ℱ U S| ≤ ν.real S)) := (rfl)

@[grind =] theorem isExtendedCauchyFlux_iff {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} :
    IsExtendedCauchyFlux Ω σ μ ℱ ↔
      IsOpen Ω ∧ IsConcentratedOn σ Ω ∧ IsMeasureConcentratedOn μ Ω ∧ IsFiniteMeasure μ ∧
        (∀ U, IsOpen U → U ⊆ Ω → ℱ U (frontier U) = σ U) ∧
        (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ S T, MeasurableSet S → MeasurableSet T →
          S ⊆ frontier U → T ⊆ frontier U → Disjoint S T → ℱ U (S ∪ T) = ℱ U S + ℱ U T) ∧
        (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ V ∈ extendedAdaptedOpenClass Ω μ,
          ∀ A, IsOpen A → A ∩ U = A ∩ V → ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V)) ∧
        (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ ν, IsCollarWeakStarLimit univ μ U ν →
          ∀ S, MeasurableSet S → S ⊆ frontier U → |ℱ U S| ≤ ν.real S) := Iff.rfl

theorem IsExtendedCauchyFlux.isOpen_domain {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) : IsOpen Ω := h.1

theorem IsExtendedCauchyFlux.isConcentratedOn_sigma {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) : IsConcentratedOn σ Ω := h.2.1

theorem IsExtendedCauchyFlux.isMeasureConcentratedOn_mu {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) : IsMeasureConcentratedOn μ Ω := h.2.2.1

theorem IsExtendedCauchyFlux.isFiniteMeasure_mu {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) : IsFiniteMeasure μ := h.2.2.2.1

theorem IsExtendedCauchyFlux.balance {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    ℱ U (frontier U) = σ U := h.2.2.2.2.1 U hU hUΩ

theorem IsExtendedCauchyFlux.additive {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) {S T : Set (Euc (Fin n))} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hSU : S ⊆ frontier U) (hTU : T ⊆ frontier U) (hdisj : Disjoint S T) :
    ℱ U (S ∪ T) = ℱ U S + ℱ U T := h.2.2.2.2.2.1 U hU S T hS hT hSU hTU hdisj

theorem IsExtendedCauchyFlux.localize {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) {U V A : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) (hV : V ∈ extendedAdaptedOpenClass Ω μ)
    (hA : IsOpen A) (heq : A ∩ U = A ∩ V) :
    ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V) := h.2.2.2.2.2.2.1 U hU V hV A hA heq

theorem IsExtendedCauchyFlux.abs_le_collarWeakStarLimit {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) {ν : Measure (Euc (Fin n))}
    (hν : IsCollarWeakStarLimit univ μ U ν) {S : Set (Euc (Fin n))} (hS : MeasurableSet S)
    (hSU : S ⊆ frontier U) : |ℱ U S| ≤ ν.real S := h.2.2.2.2.2.2.2 U hU ν hν S hS hSU

theorem IsExtendedCauchyFlux.apply_empty {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) : ℱ U ∅ = 0 := by
  have hadd := h.additive hU MeasurableSet.empty MeasurableSet.empty (empty_subset _)
    (empty_subset _) (disjoint_empty _)
  rw [empty_union] at hadd; linarith

/-- Every extended Cauchy flux in $\Omega$ is a Cauchy flux in the sense of Definition 6.4
(`main.tex` line 4685). -/
theorem IsExtendedCauchyFlux.isCauchyFlux {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (h : IsExtendedCauchyFlux Ω σ μ ℱ) : IsCauchyFlux Ω σ μ ℱ := by
  refine isCauchyFlux_iff.mpr ⟨h.isOpen_domain, h.isConcentratedOn_sigma,
    h.isMeasureConcentratedOn_mu, h.isFiniteMeasure_mu,
    fun U hU hUΩ ↦ h.balance hU hUΩ.subset,
    fun U hU S T ↦ h.additive (adaptedOpenClass_subset_extendedAdaptedOpenClass Ω μ hU),
    fun U hU V hV A hA _ heq ↦ h.localize
      (adaptedOpenClass_subset_extendedAdaptedOpenClass Ω μ hU)
      (adaptedOpenClass_subset_extendedAdaptedOpenClass Ω μ hV) hA heq,
    fun U hU ν hν S ↦ h.abs_le_collarWeakStarLimit
      (adaptedOpenClass_subset_extendedAdaptedOpenClass Ω μ hU)
      ((isCollarWeakStarLimit_univ_iff h.isOpen_domain (mem_adaptedOpenClass.mp hU).2.1 μ ν).mpr
        hν)⟩

private lemma signedMeasure_eq_of_frontier_eq_ext {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    {U : Set (Euc (Fin n))} {τ₁ τ₂ : SignM n} (h₁ : IsConcentratedOn τ₁ (frontier U))
    (h₂ : IsConcentratedOn τ₂ (frontier U))
    (heq₁ : ∀ S, MeasurableSet S → S ⊆ frontier U → τ₁ S = ℱ U S)
    (heq₂ : ∀ S, MeasurableSet S → S ⊆ frontier U → τ₂ S = ℱ U S) : τ₁ = τ₂ := by
  ext B hB
  have hfr : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have hzero (τ : SignM n) (hτ : IsConcentratedOn τ (frontier U)) : τ B = τ (B ∩ frontier U) := by
    have h0 : τ (B \ frontier U) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hfr.compl).mp (isConcentratedOn_iff.mp hτ)
        (B \ frontier U) (fun _ hx ↦ hx.2) (hB.diff hfr)
    conv_lhs => rw [← Set.inter_union_sdiff B (frontier U)]
    rw [τ.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.inter hfr)
      (hB.diff hfr), h0, add_zero]
  rw [hzero τ₁ h₁, hzero τ₂ h₂, heq₁ _ (hB.inter hfr) inter_subset_right,
    heq₂ _ (hB.inter hfr) inter_subset_right]

/-- Measure representation of an extended Cauchy flux on $U \in \overline{\mathcal{O}}_\mu$
(analogous to Lemma 7.1). -/
theorem existsUnique_extendedDomainCauchyFluxMeasure {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) :
    ∃! τ : SignM n, IsConcentratedOn τ (frontier U) ∧
      (∀ S, MeasurableSet S → S ⊆ frontier U → τ S = ℱ U S) ∧
      ∀ ν, IsCollarWeakStarLimit univ μ U ν → τ.variation ≤ ν := by
  obtain ⟨ν₀, hν₀⟩ := exists_isCollarWeakStarLimit (mem_extendedAdaptedOpenClass_iff_global_univ.mp
    hU).2
  let _ := hν₀.isFiniteMeasure
  classical
  let m : Set (Euc (Fin n)) → ℝ := fun B ↦ if MeasurableSet B then ℱ U (B ∩ frontier U) else 0
  have hfr_meas : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have hm_union : ∀ f : ℕ → Set (Euc (Fin n)), (∀ i, MeasurableSet (f i)) →
      Pairwise (Disjoint on f) → HasSum (fun i ↦ m (f i)) (m (⋃ i, f i)) := by
    intro f hf hdisj
    let g : ℕ → Set (Euc (Fin n)) := fun i ↦ f i ∩ frontier U
    have hg_meas : ∀ i, MeasurableSet (g i) := fun i ↦ (hf i).inter hfr_meas
    have hg_sub : ∀ i, g i ⊆ frontier U := fun _ ↦ inter_subset_right
    have hg_disj : Pairwise (Disjoint on g) :=
      hdisj.mono fun _ _ hij ↦ hij.mono inter_subset_left inter_subset_left
    have hfin_sum (N : ℕ) : ∑ i ∈ Finset.range N, ℱ U (g i) =
        ℱ U (⋃ i ∈ Finset.range N, g i) := by
      induction N with
      | zero => simp [hℱ.apply_empty hU]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hunion_succ : (⋃ i ∈ Finset.range (N + 1), g i) =
            (⋃ i ∈ Finset.range N, g i) ∪ g N := by
          ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, Nat.lt_succ_iff,
            le_iff_lt_or_eq]; aesop
        rw [hunion_succ, hℱ.additive hU
          ((Finset.range N).measurableSet_biUnion fun i _ ↦ hg_meas i) (hg_meas N)
          (iUnion₂_subset fun i _ ↦ hg_sub i) (hg_sub N)
          (disjoint_iUnion₂_left.mpr fun i hi ↦ hg_disj (Finset.mem_range.mp hi).ne)]
    let R : ℕ → Set (Euc (Fin n)) := fun N ↦ ⋃ i ≥ N, g i
    have hR_meas : ∀ N, MeasurableSet (R N) :=
      fun N ↦ MeasurableSet.biUnion (to_countable _) fun i _ ↦ hg_meas i
    have hR_anti : Antitone R := fun _ _ hle ↦
      iUnion₂_subset fun i hi ↦ subset_iUnion₂_of_subset i (hle.trans hi) subset_rfl
    have hR_inter : (⋂ N, R N) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨k₀, -, hxk₀⟩ := mem_iUnion₂.mp (mem_iInter.mp hx 0)
      obtain ⟨k₁, hk₁, hxk₁⟩ := mem_iUnion₂.mp (mem_iInter.mp hx (k₀ + 1))
      exact disjoint_left.mp (hg_disj (by omega : k₀ ≠ k₁)) hxk₀ hxk₁
    have hR_tend : Tendsto (fun N ↦ ν₀.real (R N)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (fun N ↦ (hR_meas N).nullMeasurableSet) hR_anti
        ⟨0, measure_ne_top ν₀ (R 0)⟩
      rw [hR_inter, measure_empty] at ht
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp only [m, hf, MeasurableSet.iUnion hf, ↓reduceIte, iUnion_inter]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hR_tend
      have hpart : (⋃ i, g i) = (⋃ i ∈ Finset.range N, g i) ∪ R N := by
        ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, R, ge_iff_le]
        exact ⟨fun ⟨i, hi⟩ ↦ (lt_or_ge i N).imp (fun h ↦ ⟨i, h, hi⟩) (fun h ↦ ⟨i, h, hi⟩),
          fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩) (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩
      have hdisj_part : Disjoint (⋃ i ∈ Finset.range N, g i) (R N) :=
        disjoint_iUnion₂_left.mpr fun i hi ↦ disjoint_iUnion₂_right.mpr fun j hj ↦
          hg_disj (lt_of_lt_of_le (Finset.mem_range.mp hi) hj).ne
      have hdiff : ∑ i ∈ Finset.range N, ℱ U (g i) - ℱ U (⋃ i, g i) = -ℱ U (R N) := by
        rw [hfin_sum N, hpart, hℱ.additive hU
          ((Finset.range N).measurableSet_biUnion fun i _ ↦ hg_meas i) (hR_meas N)
          (iUnion₂_subset fun i _ ↦ hg_sub i) (iUnion₂_subset fun i _ ↦ hg_sub i)
          hdisj_part]; ring
      rw [hdiff, Real.norm_eq_abs, abs_neg]
      exact hℱ.abs_le_collarWeakStarLimit hU hν₀ (hR_meas N)
        (iUnion₂_subset fun i _ ↦ hg_sub i)
    · have hsum_ν : Summable fun i ↦ ν₀.real (g i) := by
        simp_rw [Measure.real]
        exact ENNReal.summable_toReal (by
          rw [← measure_iUnion hg_disj hg_meas]; exact measure_ne_top ν₀ _)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsum_ν
      simp only [m, hf i, ↓reduceIte, Real.norm_eq_abs]
      exact hℱ.abs_le_collarWeakStarLimit hU hν₀ (hg_meas i) (hg_sub i)
  let τ : SignM n :=
    { measureOf' := m
      empty' := by simp [m, hℱ.apply_empty hU]
      not_measurable' := fun B hB ↦ by simp [m, hB]
      m_iUnion' := fun f hf hd ↦ hm_union f hf hd }
  have hτ_var : ∀ ν, IsCollarWeakStarLimit univ μ U ν → τ.variation ≤ ν.restrict (frontier U) :=
    fun ν hν ↦ by
      let _ := hν.isFiniteMeasure
      refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
      have hval : τ E = ℱ U (E ∩ frontier U) := by change m E = _; simp [m, hE]
      rw [hval, Real.eNorm_eq_ofReal_abs, Measure.restrict_apply hE]
      exact (ENNReal.ofReal_le_ofReal (hℱ.abs_le_collarWeakStarLimit hU hν
        (hE.inter hfr_meas) inter_subset_right)).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top ν _))
  have hτ_conc : IsConcentratedOn τ (frontier U) := by
    rw [isConcentratedOn_iff]
    exact nonpos_iff_eq_zero.mp ((hτ_var ν₀ hν₀ (frontier U)ᶜ).trans_eq
      (by rw [Measure.restrict_apply hfr_meas.compl, compl_inter_self, measure_empty]))
  have hτ_apply : ∀ S, MeasurableSet S → S ⊆ frontier U → τ S = ℱ U S := fun S hS hSU ↦ by
    change m S = _; simp [m, hS, inter_eq_self_of_subset_left hSU]
  exact ⟨τ, ⟨hτ_conc, hτ_apply, fun ν hν ↦ (hτ_var ν hν).trans Measure.restrict_le_self⟩,
    fun τ' ⟨hτ'_conc, hτ'_apply, _⟩ ↦
      signedMeasure_eq_of_frontier_eq_ext hτ'_conc hτ_conc hτ'_apply hτ_apply⟩

/-- Signed Borel measure on $\partial U$ representing an extended Cauchy flux $\mathcal{F}_U$ for
$U \in \overline{\mathcal{O}}_\mu$, totalized to `0` outside its domain. -/
noncomputable def extendedDomainCauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) : SignM n :=
  cauchyFluxMeasure Ω ℱ U

theorem extendedDomainCauchyFluxMeasure_eq_cauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    extendedDomainCauchyFluxMeasure Ω ℱ U = cauchyFluxMeasure Ω ℱ U := (rfl)

@[simp] theorem isConcentratedOn_extendedDomainCauchyFluxMeasure (Ω : Set (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (U : Set (Euc (Fin n))) :
    IsConcentratedOn (extendedDomainCauchyFluxMeasure Ω ℱ U) (frontier U) :=
  isConcentratedOn_cauchyFluxMeasure Ω ℱ U

private lemma extendedDomainCauchyFluxMeasure_eq_unique {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) :
    extendedDomainCauchyFluxMeasure Ω ℱ U =
      (existsUnique_extendedDomainCauchyFluxMeasure hℱ hU).choose := by
  classical
  obtain ⟨hτ_conc, hτ_apply, _⟩ :=
    (existsUnique_extendedDomainCauchyFluxMeasure hℱ hU).choose_spec.1
  rw [extendedDomainCauchyFluxMeasure_eq_cauchyFluxMeasure, cauchyFluxMeasure_def]
  split_ifs with h
  · exact signedMeasure_eq_of_frontier_eq_ext h.2.2.choose_spec.1 hτ_conc
      h.2.2.choose_spec.2 hτ_apply
  · exact False.elim <| h ⟨hℱ.isOpen_domain, (mem_extendedAdaptedOpenClass.mp hU).2.1,
      ⟨(existsUnique_extendedDomainCauchyFluxMeasure hℱ hU).choose, hτ_conc, hτ_apply⟩⟩

theorem extendedDomainCauchyFluxMeasure_apply {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) {S : Set (Euc (Fin n))} (hS : MeasurableSet S)
    (hSU : S ⊆ frontier U) :
    extendedDomainCauchyFluxMeasure Ω ℱ U S = ℱ U S := by
  rw [extendedDomainCauchyFluxMeasure_eq_unique hℱ hU]
  exact (existsUnique_extendedDomainCauchyFluxMeasure hℱ hU).choose_spec.1.2.1 S hS hSU

theorem extendedDomainCauchyFluxMeasure_apply_eq_inter_frontier {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    extendedDomainCauchyFluxMeasure Ω ℱ U B = ℱ U (B ∩ frontier U) := by
  have hfr : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have h0 : extendedDomainCauchyFluxMeasure Ω ℱ U (B \ frontier U) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hfr.compl).mp
      (isConcentratedOn_iff.mp (isConcentratedOn_extendedDomainCauchyFluxMeasure Ω ℱ U))
      (B \ frontier U) (fun _ hx ↦ hx.2) (hB.diff hfr)
  conv_lhs => rw [← Set.inter_union_sdiff B (frontier U)]
  rw [(extendedDomainCauchyFluxMeasure Ω ℱ U).of_union
    (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.inter hfr) (hB.diff hfr),
    h0, add_zero, extendedDomainCauchyFluxMeasure_apply hℱ hU (hB.inter hfr) inter_subset_right]

theorem extendedDomainCauchyFluxMeasure_frontier {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) :
    extendedDomainCauchyFluxMeasure Ω ℱ U (frontier U) = σ U := by
  rw [extendedDomainCauchyFluxMeasure_apply hℱ hU isClosed_frontier.measurableSet subset_rfl]
  exact hℱ.balance (mem_extendedAdaptedOpenClass.mp hU).1 (mem_extendedAdaptedOpenClass.mp hU).2.1

theorem variation_extendedDomainCauchyFluxMeasure_le {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) {ν : Measure (Euc (Fin n))}
    (hν : IsCollarWeakStarLimit univ μ U ν) :
    (extendedDomainCauchyFluxMeasure Ω ℱ U).variation ≤ ν := by
  rw [extendedDomainCauchyFluxMeasure_eq_unique hℱ hU]
  exact (existsUnique_extendedDomainCauchyFluxMeasure hℱ hU).choose_spec.1.2.2 ν hν

/-- Measure-level localization of `extendedDomainCauchyFluxMeasure` on arbitrary open subsets
$A \subseteq \mathbb{R}^n$. -/
theorem extendedDomainCauchyFluxMeasure_restrict_open_eq {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsExtendedCauchyFlux Ω σ μ ℱ) {U V A : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass Ω μ) (hV : V ∈ extendedAdaptedOpenClass Ω μ)
    (hA : IsOpen A) (heq : A ∩ U = A ∩ V) :
    (extendedDomainCauchyFluxMeasure Ω ℱ U).restrict A =
      (extendedDomainCauchyFluxMeasure Ω ℱ V).restrict A := by
  refine signedMeasure_eq_of_eq_on_piSystem_univ (𝒜 := {W : Set (Euc (Fin n)) | IsOpen W})
    isPiSystem_isOpen BorelSpace.measurable_eq.symm (by simp) fun W hW ↦ ?_
  rw [VectorMeasure.restrict_apply _ hA.measurableSet hW.measurableSet,
    VectorMeasure.restrict_apply _ hA.measurableSet hW.measurableSet,
    extendedDomainCauchyFluxMeasure_apply_eq_inter_frontier hℱ hU (hW.inter hA).measurableSet,
    extendedDomainCauchyFluxMeasure_apply_eq_inter_frontier hℱ hV (hW.inter hA).measurableSet]
  refine hℱ.localize hU hV (hW.inter hA) ?_
  rw [inter_assoc, heq, ← inter_assoc]

/-- Literal $A \subseteq \Omega$ interior-localization reading of Definition 10.6 (`main.tex`
lines 4656–4662 combined literally with `main.tex` line 2370). -/
def IsExtendedCauchyFluxLiteralInteriorLoc (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) : Prop :=
  IsOpen Ω ∧ IsConcentratedOn σ Ω ∧ IsMeasureConcentratedOn μ Ω ∧ IsFiniteMeasure μ ∧
  (∀ U, IsOpen U → U ⊆ Ω → ℱ U (frontier U) = σ U) ∧
  (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ S T, MeasurableSet S → MeasurableSet T →
    S ⊆ frontier U → T ⊆ frontier U → Disjoint S T → ℱ U (S ∪ T) = ℱ U S + ℱ U T) ∧
  (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ V ∈ extendedAdaptedOpenClass Ω μ,
    ∀ A, IsOpen A → A ⊆ Ω → A ∩ U = A ∩ V → ℱ U (A ∩ frontier U) = ℱ V (A ∩ frontier V)) ∧
  (∀ U ∈ extendedAdaptedOpenClass Ω μ, ∀ ν, IsCollarWeakStarLimit univ μ U ν →
    ∀ S, MeasurableSet S → S ⊆ frontier U → |ℱ U S| ≤ ν.real S)

/-- **Two-dimensional counterexample (`n = 2 ≥ 2`) to literal $A \subseteq \Omega$ localization in
Definition 10.6 (`main.tex:4656–4662` vs. `main.tex:2370, 4680–4681`)**: on $\Omega = (0, 1)^2
\subset \mathbb{R}^2$ with $\sigma = 0$ and $\mu = (\mathcal{L}^1 \mathbin{\llcorner} (0, 1))_*
(t \mapsto (t, 1/2))$, both $0$ and the boundary dipole flux $\widetilde{\mathcal{F}}_\Omega =
\delta_{(0, 1/2)} - \delta_{(1, 1/2)}$ satisfy `IsExtendedCauchyFluxLiteralInteriorLoc Ω 0 μ` and
agree identically on all open $U \subsetneq \Omega$ (hence extend the same zero Cauchy flux on
$\mathcal{O}_\mu$), yet $\Omega \in \overline{\mathcal{O}}_\mu$ and
$\widetilde{\mathcal{F}}_\Omega(\{(0, 1/2)\}) = 1 \neq 0$. -/
theorem exists_two_literal_extendedCauchyFluxes_same_cauchyFlux_dim_two :
    ∃ (Ω : Set (Euc (Fin 2))) (μ : Measure (Euc (Fin 2)))
      (ℱ₁ ℱ₂ : Set (Euc (Fin 2)) → Set (Euc (Fin 2)) → ℝ) (p : Euc (Fin 2)),
      IsExtendedCauchyFluxLiteralInteriorLoc Ω 0 μ ℱ₁ ∧
      IsExtendedCauchyFluxLiteralInteriorLoc Ω 0 μ ℱ₂ ∧
      IsCauchyFlux Ω 0 μ ℱ₁ ∧
      (∀ U, IsOpen U → U ⊂ Ω → ∀ S, ℱ₁ U S = ℱ₂ U S) ∧
      Ω ∈ extendedAdaptedOpenClass Ω μ ∧ p ∈ frontier Ω ∧
      ℱ₁ Ω {p} = 0 ∧ ℱ₂ Ω {p} = 1 := by
  classical
  let Ω : Set (Euc (Fin 2)) := openCube (fun _ ↦ 0) (fun _ ↦ 1)
  have hΩ_open : IsOpen Ω := isOpen_openCube _ _
  have hab01 : ∀ i : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  let seg : ℝ → Euc (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 1 / 2]
  have hseg_cont : Continuous seg :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  let μ : Measure (Euc (Fin 2)) := (volume.restrict (Ioo (0 : ℝ) 1)).map seg
  have hseg_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : seg t ∈ Ω := by
    rw [mem_openCube]; intro i; fin_cases i <;> [exact ht; norm_num [seg]]
  have hμ_conc : IsMeasureConcentratedOn μ Ω := by
    rw [isMeasureConcentratedOn_iff,
      Measure.map_apply hseg_cont.measurable hΩ_open.measurableSet.compl,
      Measure.restrict_apply (hseg_cont.measurable hΩ_open.measurableSet.compl)]
    have hemp : seg ⁻¹' Ωᶜ ∩ Ioo (0 : ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ⟨htc, htI⟩ ↦ htc (hseg_mem htI)
    rw [hemp, measure_empty]
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hseg_cont.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let p₀ : Euc (Fin 2) := seg 0
  let p₁ : Euc (Fin 2) := seg 1
  have hp₀_fr : p₀ ∈ frontier Ω := by
    rw [hΩ_open.frontier_eq, closure_openCube hab01]
    refine ⟨mem_closedCube.mpr fun i ↦ ?_, fun h ↦ ?_⟩
    · fin_cases i <;> norm_num [p₀, seg]
    · have h0 := (mem_openCube.mp h) 0; norm_num [p₀, seg] at h0
  have hp₁_fr : p₁ ∈ frontier Ω := by
    rw [hΩ_open.frontier_eq, closure_openCube hab01]
    refine ⟨mem_closedCube.mpr fun i ↦ ?_, fun h ↦ ?_⟩
    · fin_cases i <;> norm_num [p₁, seg]
    · have h0 := (mem_openCube.mp h) 0; norm_num [p₁, seg] at h0
  have hp_ne : p₀ ≠ p₁ := fun h ↦ by
    have h0 := congrArg (fun x : Euc (Fin 2) ↦ x.ofLp 0) h
    norm_num [p₀, p₁, seg] at h0
  have hcol_tend : TendstoWeakStarOn univ (𝓝[>] 0) (collarScaledMeasure univ μ Ω)
      (Measure.dirac p₀ + Measure.dirac p₁) := by
    refine tendstoWeakStarOn_iff.mpr ⟨isMeasureConcentratedOn_univ _, inferInstance,
      fun φ hφ hc _ ↦ ?_⟩
    rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hc)
      (hφ.integrable_of_hasCompactSupport hc), integral_dirac, integral_dirac]
    let g : ℝ → ℝ := φ ∘ seg
    have hg_cont : Continuous g := hφ.comp hseg_cont
    have hg_int_Ioo : ∀ a b : ℝ, IntegrableOn g (Ioo a b) volume := fun a b ↦
      hg_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    have hconst_int_Ioo : ∀ c a b : ℝ, IntegrableOn (fun _ ↦ c) (Ioo a b) volume := fun c a b ↦
      continuousOn_const.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    have ht0 : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ t in Ioo 0 ε, g t ∂volume) (𝓝[>] 0) (𝓝 (g 0)) := by
      rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (η / 2)
        (half_pos hη)
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε_pos, hε_lt⟩
      have hc_int : ε⁻¹ * ∫ _ in Ioo (0 : ℝ) ε, g 0 ∂volume = g 0 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, inv_mul_cancel_left₀ hε_pos.ne']
      rw [Real.dist_eq, ← hc_int, ← mul_sub, ← integral_sub
        (hg_int_Ioo 0 ε) (hconst_int_Ioo (g 0) 0 ε),
        abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
      have hle : ‖∫ t in Ioo 0 ε, (g t - g 0) ∂volume‖ ≤ (η / 2) * ε := by
        have h1 := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioo (0 : ℝ) ε))
          (C := η / 2) <| (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
            have hd := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hε_lt)
            rw [Real.dist_eq] at hd; exact (Real.norm_eq_abs _).trans_le hd.le
        simpa [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hε_pos.le] using h1
      calc ε⁻¹ * ‖∫ t in Ioo 0 ε, (g t - g 0) ∂volume‖
          ≤ ε⁻¹ * ((η / 2) * ε) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε_pos.le)
        _ = η / 2 := by field_simp [hε_pos.ne']
        _ < η := half_lt_self hη
    have ht1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ t in Ioo (1 - ε) 1, g t ∂volume) (𝓝[>] 0)
        (𝓝 (g 1)) := by
      rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (η / 2)
        (half_pos hη)
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε_pos, hε_lt⟩
      have hc_int : ε⁻¹ * ∫ _ in Ioo (1 - ε) 1, g 1 ∂volume = g 1 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_sub_cancel,
          ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, inv_mul_cancel_left₀ hε_pos.ne']
      rw [Real.dist_eq, ← hc_int, ← mul_sub, ← integral_sub
        (hg_int_Ioo (1 - ε) 1) (hconst_int_Ioo (g 1) (1 - ε) 1),
        abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
      have hle : ‖∫ t in Ioo (1 - ε) 1, (g t - g 1) ∂volume‖ ≤ (η / 2) * ε := by
        have h1 := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioo (1 - ε) 1))
          (C := η / 2) <| (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
            have hd := hδ (by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
              linarith [ht.1])
            rw [Real.dist_eq] at hd; exact (Real.norm_eq_abs _).trans_le hd.le
        simpa [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_sub_cancel,
          ENNReal.toReal_ofReal hε_pos.le] using h1
      calc ε⁻¹ * ‖∫ t in Ioo (1 - ε) 1, (g t - g 1) ∂volume‖
          ≤ ε⁻¹ * ((η / 2) * ε) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε_pos.le)
        _ = η / 2 := by field_simp [hε_pos.ne']
        _ < η := half_lt_self hη
    refine (ht0.add ht1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε_pos, hε_lt⟩
    have hpar : closure (parallelSet Ω ε) = closedCube (fun _ ↦ ε) (fun _ ↦ 1 - ε) := by
      rw [parallelSet_openCube_eq (by omega) _ _ hε_pos,
        closure_openCube (fun _ ↦ by linarith)]
      congr 1; ext i; simp
    have hpre : seg ⁻¹' (Ω \ closure (parallelSet Ω ε)) ∩ Ioo 0 1 =
        Ioo 0 ε ∪ Ioo (1 - ε) 1 := by
      rw [hpar]
      ext t; simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_closedCube,
        mem_union, mem_Ioo]
      constructor
      · rintro ⟨⟨_, hnot⟩, ht0, ht1⟩
        by_contra hcon
        rw [not_or] at hcon
        have hle1 : ε ≤ t := by_contra fun hlt ↦ hcon.1 ⟨ht0, not_le.mp hlt⟩
        have hle2 : t ≤ 1 - ε := by_contra fun hgt ↦ hcon.2 ⟨not_le.mp hgt, ht1⟩
        refine hnot fun i ↦ ?_
        fin_cases i
        · exact ⟨hle1, hle2⟩
        · constructor <;> norm_num [seg] <;> linarith
      · rintro (⟨ht0, htε⟩ | ⟨ht1ε, ht1⟩)
        · refine ⟨⟨hseg_mem ⟨ht0, by linarith⟩, fun hc ↦ ?_⟩, ht0, by linarith⟩
          have hc0 := hc 0; norm_num [seg] at hc0; linarith [hc0.1]
        · refine ⟨⟨hseg_mem ⟨by linarith, ht1⟩, fun hc ↦ ?_⟩, by linarith, ht1⟩
          have hc0 := hc 0; norm_num [seg] at hc0; linarith [hc0.2]
    have hcm : MeasurableSet (Ω \ closure (parallelSet Ω ε)) :=
      (hΩ_open.sdiff isClosed_closure).measurableSet
    rw [collarScaledMeasure_def, univ_inter, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hε_pos.le), smul_eq_mul,
      ← integral_indicator hcm,
      integral_map hseg_cont.aemeasurable
        (hφ.aestronglyMeasurable.indicator hcm)]
    have hind_eq : ∀ t, (Ω \ closure (parallelSet Ω ε)).indicator φ (seg t) =
        (seg ⁻¹' (Ω \ closure (parallelSet Ω ε))).indicator g t := fun t ↦ by
      by_cases ht : seg t ∈ Ω \ closure (parallelSet Ω ε)
      · rw [indicator_of_mem ht, indicator_of_mem (mem_preimage.mpr ht)]; rfl
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt mem_preimage.mp ht)]
    simp_rw [hind_eq]
    rw [integral_indicator (hseg_cont.measurable hcm),
      Measure.restrict_restrict (hseg_cont.measurable hcm), hpre,
      setIntegral_union (disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1])
        measurableSet_Ioo (hg_int_Ioo 0 ε) (hg_int_Ioo (1 - ε) 1), mul_add]
  have hΩ_ext : Ω ∈ extendedAdaptedOpenClass Ω μ := by
    rw [mem_extendedAdaptedOpenClass_iff_collarLimInf]
    refine ⟨hΩ_open, subset_rfl, ?_⟩
    rw [collarLimInf_eq_liminf_sdiff_closure_parallelSet]
    have hbdd_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ENNReal.ofReal ε⁻¹ * μ (Ω \ closure (parallelSet Ω ε)) ≤ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε_pos, hε_lt⟩
      have hpar : closure (parallelSet Ω ε) = closedCube (fun _ ↦ ε) (fun _ ↦ 1 - ε) := by
        rw [parallelSet_openCube_eq (by omega) _ _ hε_pos,
          closure_openCube (fun _ ↦ by linarith)]
        congr 1; ext i; simp
      have hcm : MeasurableSet (Ω \ closure (parallelSet Ω ε)) :=
        (hΩ_open.sdiff isClosed_closure).measurableSet
      rw [Measure.map_apply hseg_cont.measurable hcm,
        Measure.restrict_apply (hseg_cont.measurable hcm)]
      have hsub : seg ⁻¹' (Ω \ closure (parallelSet Ω ε)) ∩ Ioo 0 1 ⊆
          Ioo 0 ε ∪ Ioo (1 - ε) 1 := fun t ⟨⟨_, hnot⟩, ht0, ht1⟩ ↦ by
        rw [hpar] at hnot
        by_contra hcon
        rw [mem_union, not_or] at hcon
        have hle1 : ε ≤ t := by_contra fun hlt ↦ hcon.1 ⟨ht0, not_le.mp hlt⟩
        have hle2 : t ≤ 1 - ε := by_contra fun hgt ↦ hcon.2 ⟨not_le.mp hgt, ht1⟩
        exact hnot (mem_closedCube.mpr fun i ↦ by
          fin_cases i <;> [exact ⟨hle1, hle2⟩; constructor <;> norm_num [seg] <;> linarith])
      have hm_le : volume (seg ⁻¹' (Ω \ closure (parallelSet Ω ε)) ∩ Ioo 0 1) ≤
          ENNReal.ofReal (2 * ε) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
        rw [Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_sub_cancel,
          ← ENNReal.ofReal_add hε_pos.le hε_pos.le, two_mul]
      calc ENNReal.ofReal ε⁻¹ * volume (seg ⁻¹' (Ω \ closure (parallelSet Ω ε)) ∩ Ioo 0 1)
          ≤ ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (2 * ε) := mul_le_mul_right hm_le _
        _ = 2 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hε_pos.le), mul_comm,
              mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one, ENNReal.ofReal_ofNat]
    exact ((Filter.liminf_le_liminf hbdd_ev).trans_eq (liminf_const (f := 𝓝[>] (0 : ℝ)) 2)).trans_lt
      (by norm_num)
  let ℱ₁ : Set (Euc (Fin 2)) → Set (Euc (Fin 2)) → ℝ := fun _ _ ↦ 0
  let ℱ₂ : Set (Euc (Fin 2)) → Set (Euc (Fin 2)) → ℝ := fun U S ↦
    if U = Ω then (if p₀ ∈ S then (1 : ℝ) else 0) - (if p₁ ∈ S then (1 : ℝ) else 0) else 0
  have hℱ₁_lit : IsExtendedCauchyFluxLiteralInteriorLoc Ω 0 μ ℱ₁ := by
    unfold IsExtendedCauchyFluxLiteralInteriorLoc
    exact ⟨hΩ_open, isConcentratedOn_zero _, hμ_conc, hμ_fin,
      fun _ _ _ ↦ by simp [ℱ₁], fun _ _ _ _ _ _ _ _ _ ↦ by simp [ℱ₁],
      fun _ _ _ _ _ _ _ _ ↦ by simp [ℱ₁], fun _ _ _ _ _ _ _ ↦ by simp [ℱ₁]⟩
  have hℱ₁_cf : IsCauchyFlux Ω 0 μ ℱ₁ :=
    isCauchyFlux_iff.mpr ⟨hΩ_open, isConcentratedOn_zero _, hμ_conc, hμ_fin,
      fun _ _ _ ↦ by simp [ℱ₁], fun _ _ _ _ _ _ _ _ _ ↦ by simp [ℱ₁],
      fun _ _ _ _ _ _ _ _ ↦ by simp [ℱ₁], fun _ _ _ _ _ _ _ ↦ by simp [ℱ₁]⟩
  have hℱ₂_lit : IsExtendedCauchyFluxLiteralInteriorLoc Ω 0 μ ℱ₂ := by
    unfold IsExtendedCauchyFluxLiteralInteriorLoc
    refine ⟨hΩ_open, isConcentratedOn_zero _, hμ_conc, hμ_fin, ?_, ?_, ?_, ?_⟩
    · intro U _ _
      by_cases hU : U = Ω
      · subst hU; simp [ℱ₂, hp₀_fr, hp₁_fr]
      · simp [ℱ₂, hU]
    · intro U _ S T _ _ _ _ hdisj
      by_cases hU : U = Ω
      · subst hU
        dsimp only [ℱ₂]
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
        have hn0 : ¬ (p₀ ∈ S ∧ p₀ ∈ T) := fun h ↦ disjoint_left.mp hdisj h.1 h.2
        have hn1 : ¬ (p₁ ∈ S ∧ p₁ ∈ T) := fun h ↦ disjoint_left.mp hdisj h.1 h.2
        by_cases h0S : p₀ ∈ S <;> by_cases h0T : p₀ ∈ T <;>
          by_cases h1S : p₁ ∈ S <;> by_cases h1T : p₁ ∈ T <;>
          simp_all
      · simp [ℱ₂, hU]
    · intro U hU V hV A hA hAΩ heq
      have hU_open := (mem_extendedAdaptedOpenClass.mp hU).1
      have hV_open := (mem_extendedAdaptedOpenClass.mp hV).1
      dsimp [ℱ₂]
      by_cases hUΩ_eq : U = Ω
      · subst hUΩ_eq
        have hAV : A ⊆ V := fun x hx ↦ ((Set.ext_iff.mp heq x).mp ⟨hx, hAΩ hx⟩).2
        have hemp1 : A ∩ frontier Ω = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxfr⟩ ↦
            (hΩ_open.frontier_eq ▸ hxfr).2 (hAΩ hxA)
        have hemp2 : A ∩ frontier V = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxfr⟩ ↦
            (hV_open.frontier_eq ▸ hxfr).2 (hAV hxA)
        rw [hemp1, hemp2]; by_cases hVΩ_eq : V = Ω <;> simp [hVΩ_eq]
      · by_cases hVΩ_eq : V = Ω
        · subst hVΩ_eq
          have hAU : A ⊆ U := fun x hx ↦ ((Set.ext_iff.mp heq x).mpr ⟨hx, hAΩ hx⟩).2
          have hemp1 : A ∩ frontier U = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxfr⟩ ↦
              (hU_open.frontier_eq ▸ hxfr).2 (hAU hxA)
          have hemp2 : A ∩ frontier Ω = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxfr⟩ ↦
              (hΩ_open.frontier_eq ▸ hxfr).2 (hAΩ hxA)
          rw [hemp1, hemp2]; simp [hUΩ_eq]
        · simp [hUΩ_eq, hVΩ_eq]
    · intro U _ ν hν S hS _
      by_cases hU : U = Ω
      · subst hU
        dsimp only [ℱ₂]
        rw [ite_eq_left rfl]
        obtain ⟨εs, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hν
        have hν_eq : ν = Measure.dirac p₀ + Measure.dirac p₁ :=
          tendstoWeakStarOn_unique isOpen_univ hweak
            (hcol_tend.comp_tendsto
               (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
                 (Eventually.of_forall hε_pos)))
        rw [hν_eq, Measure.real_def, add_apply, Measure.dirac_apply' p₀ hS,
          Measure.dirac_apply' p₁ hS]
        by_cases h0 : p₀ ∈ S <;> by_cases h1 : p₁ ∈ S
        · simp only [h0, h1, ↓reduceIte, sub_self, abs_zero, ENNReal.toReal_nonneg]
        · simp [h0, h1]
        · simp [h0, h1]
        · simp [h0, h1]
      · simp only [ℱ₂, ite_eq_right hU, abs_zero]; exact measureReal_nonneg
  refine ⟨Ω, μ, ℱ₁, ℱ₂, p₀, hℱ₁_lit, hℱ₂_lit, hℱ₁_cf,
    fun U _ hss S ↦ by simp [ℱ₁, ℱ₂, hss.ne],
    hΩ_ext, hp₀_fr, rfl, ?_⟩
  simp [ℱ₂, hp_ne.symm]

end ExtendedCauchyFluxDefs

/-! ### 2. Extended normal-trace Cauchy flux and sufficiency direction of Theorem 10.7 -/

section ExtendedSufficiency

variable {n : ℕ}

private lemma polarDecomposition_ae_ext (ν : SignM n) :
    ∃ D₁ : Euc (Fin n) → ℝ, Measurable D₁ ∧ (∀ x, |D₁ x| = 1) ∧
      ν.variation.withDensityᵥ D₁ = ν := by
  let m := ν.variation; let g_rn := ν.rnDeriv m
  have hg_meas : Measurable g_rn := SignedMeasure.measurable_rnDeriv ν m
  let A₁ : Set (Euc (Fin n)) := {x | |g_rn x| = 1}
  have hA₁ : MeasurableSet A₁ :=
    (continuous_abs.measurable.comp hg_meas) (measurableSet_singleton 1)
  classical
  let D₁ : Euc (Fin n) → ℝ := A₁.piecewise g_rn (fun _ ↦ 1)
  have hD₁_ae : D₁ =ᵐ[m] g_rn :=
    ((VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν).mono fun x hx ↦ by
      rwa [VectorMeasure.scalarRNDeriv_real, Real.norm_eq_abs] at hx).mono
      fun x (hx : x ∈ A₁) ↦ by simp [D₁, hx]
  refine ⟨D₁, hg_meas.piecewise hA₁ measurable_const, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ A₁
    · simp only [D₁, piecewise_eq_of_mem _ _ _ hx]; exact hx
    · simp [D₁, hx]
  · rw [WithDensityᵥEq.congr_ae hD₁_ae]
    exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation ν m Measure.AbsolutelyContinuous.rfl

private lemma variation_le_of_forall_c1_univ_abs_integral_le {ν : SignM n}
    {m : Measure (Euc (Fin n))} [IsFiniteMeasure m]
    (hbound : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      |∫ᵛ x, φ x ∂[mulRR; ν]| ≤ ∫ x, |φ x| ∂m) :
    ν.variation ≤ m := by
  refine (measure_le_restrict_of_forall_nonneg_integral_le isOpen_univ
    (isMeasureConcentratedOn_univ ν.variation) fun φ hφ hcφ _ hφ0 ↦ ?_).trans
      Measure.restrict_le_self
  obtain ⟨D₁, hD₁_meas, hD₁_abs, hν_rec⟩ := polarDecomposition_ae_ext ν
  have hD₁_int : Integrable D₁ ν.variation := Integrable.of_bound hD₁_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
  have hφ_int_ν : Integrable φ ν.variation := hφ.integrable_of_hasCompactSupport hcφ
  have hφ_int_m : Integrable φ m := hφ.integrable_of_hasCompactSupport hcφ
  have hφD_int : Integrable (fun x ↦ φ x * D₁ x) ν.variation :=
    hφ_int_ν.mul_bdd hD₁_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
  have hlhs_eq : ∫ x, φ x ∂ν.variation = ∫ᵛ x, (φ x * D₁ x) ∂[mulRR; ν] := by
    conv_rhs => rw [← hν_rec]
    rw [VectorMeasure.integral_mul_withDensityᵥ hD₁_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [mul_assoc, ← abs_mul_abs_self (D₁ x), hD₁_abs x, mul_one, mul_one]
  obtain ⟨Mφ, hMφ⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hφ_le_M (x : Euc (Fin n)) : |φ x| ≤ max Mφ 0 :=
    (Real.norm_eq_abs _).symm.trans_le ((hMφ ⟨x, rfl⟩).trans (le_max_left _ _))
  let θ : ℝ → ℝ := fun t ↦ Real.sin ((Real.pi / 2) * t)
  have hθ_cd : ContDiff ℝ ∞ θ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hθ_deriv (t : ℝ) : HasDerivAt θ ((Real.pi / 2) * Real.cos ((Real.pi / 2) * t)) t := by
    simpa [θ, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin ((Real.pi / 2) * t)).comp t ((hasDerivAt_id t).const_mul (Real.pi / 2))
  have hθ_lip : LipschitzWith (Real.toNNReal (Real.pi / 2)) θ :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hθ_deriv t).differentiableAt) fun t ↦ by
      rw [(hθ_deriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul,
        abs_of_pos (half_pos Real.pi_pos), Real.coe_toNNReal _ (half_pos Real.pi_pos).le]
      exact mul_le_of_le_one_right (half_pos Real.pi_pos).le (Real.abs_cos_le_one _)
  have hθ_fix {a : ℝ} (ha : |a| = 1) : θ a = a := by
    rcases abs_eq (zero_le_one' ℝ) |>.mp ha with rfl | rfl <;> simp [θ]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let C₁ : ℝ := 3 * (m.real univ + ν.variation.real univ + 1)
  have hC₁ : 0 < C₁ := by positivity
  let ε₁ : ℝ := min 1 (η / C₁)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos hη hC₁)
  obtain ⟨φt, -, hφt_dist⟩ := hφ.exists_testFunction_dist_le (Ω := (⊤ : Opens (Euc (Fin n))))
    hcφ.isCompact subset_rfl one_pos (subset_univ _) hε₁_pos
  have hφt_err (x : Euc (Fin n)) : |(φt : Euc (Fin n) → ℝ) x - φ x| ≤ ε₁ := by
    simpa [Real.dist_eq] using hφt_dist x
  have hφt_abs (x : Euc (Fin n)) : |(φt : Euc (Fin n) → ℝ) x| ≤ max Mφ 0 + 1 := by
    have h1 := abs_sub_abs_le_abs_sub ((φt : Euc (Fin n) → ℝ) x) (φ x)
    linarith [hφt_err x, hφ_le_M x, min_le_left (1 : ℝ) (η / C₁)]
  let C₂ : ℝ := 3 * (max Mφ 0 + 1) * (Real.pi + 1)
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨g₀, hcg₀, hg₀_cd, hg₀_err⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
    (memLp_one_iff_integrable.mpr hD₁_int) (div_pos hη hC₂)
  let ψ : Euc (Fin n) → ℝ := fun x ↦ (φt : Euc (Fin n) → ℝ) x * θ (g₀ x)
  have hψ_cd : ContDiff ℝ 1 ψ := ((φt.contDiff.mul (hθ_cd.comp hg₀_cd)).of_le (by simp))
  have hψ_hc : HasCompactSupport ψ := φt.hasCompactSupport.mul_right
  have hψ_bound : |∫ᵛ x, ψ x ∂[mulRR; ν]| ≤ ∫ x, φ x ∂m + η / 3 := by
    refine (hbound ψ hψ_cd hψ_hc).trans ?_
    have h1 : ∫ x, |ψ x| ∂m ≤ ∫ x, (φ x + ε₁) ∂m := by
      refine integral_mono (hψ_cd.continuous.abs.integrable_of_hasCompactSupport hψ_hc.abs)
        (hφ_int_m.add (integrable_const ε₁)) fun x ↦ ?_
      have hψ_le : |ψ x| ≤ |(φt : Euc (Fin n) → ℝ) x| := by
        dsimp [ψ]; rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have h2 := abs_sub_abs_le_abs_sub ((φt : Euc (Fin n) → ℝ) x) (φ x)
      rw [abs_of_nonneg (hφ0 x)] at h2; linarith [hφt_err x]
    rw [integral_add hφ_int_m (integrable_const ε₁), integral_const, smul_eq_mul] at h1
    have hm_le : 3 * m.real univ ≤ C₁ := by
      dsimp [C₁]; linarith [measureReal_nonneg (μ := ν.variation) (s := univ)]
    have hεm : m.real univ * ε₁ ≤ η / 3 := by
      calc m.real univ * ε₁ ≤ m.real univ * (η / C₁) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg
        _ = (3 * m.real univ / C₁) * (η / 3) := by ring
        _ ≤ 1 * (η / 3) := mul_le_mul_of_nonneg_right ((div_le_one hC₁).mpr hm_le) (by positivity)
        _ = η / 3 := one_mul _
    linarith
  have hnorm_sub_int : ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation ≤ η / C₂ := by
    have hmeas_sub : AEStronglyMeasurable (D₁ - g₀) ν.variation :=
      (hD₁_meas.sub hg₀_cd.continuous.measurable).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_sub] at hg₀_err
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_err
    rwa [ENNReal.toReal_ofReal (div_pos hη hC₂).le,
      ← integral_norm_eq_lintegral_eNorm hmeas_sub] at h1
  have hrem_bound : |∫ᵛ x, (φ x * D₁ x - ψ x) ∂[mulRR; ν]| ≤ 2 * η / 3 := by
    rw [← hν_rec, VectorMeasure.integral_mul_withDensityᵥ hD₁_int]
    have hψ_int_ν : Integrable ψ ν.variation :=
      hψ_cd.continuous.integrable_of_hasCompactSupport hψ_hc
    have hsub_int : Integrable (fun x ↦ (φ x * D₁ x - ψ x) * D₁ x) ν.variation :=
      (hφD_int.sub hψ_int_ν).mul_bdd hD₁_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
    have hdg_int : Integrable (fun x ↦ (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖)
        ν.variation :=
      (hD₁_int.sub (hg₀_cd.continuous.integrable_of_hasCompactSupport hcg₀)).norm.const_mul _
    have hrhs_int : Integrable (fun x ↦ ε₁ + (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖)
        ν.variation := (integrable_const ε₁).add hdg_int
    have hpt : ∀ x, ‖(φ x * D₁ x - ψ x) * D₁ x‖ ≤
        ε₁ + (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, hD₁_abs x, mul_one]
      have hdecomp : φ x * D₁ x - ψ x =
          (φ x - (φt : Euc (Fin n) → ℝ) x) * D₁ x +
            (φt : Euc (Fin n) → ℝ) x * (D₁ x - θ (g₀ x)) := by dsimp [ψ]; ring
      rw [hdecomp]
      have hterm1 : |(φ x - (φt : Euc (Fin n) → ℝ) x) * D₁ x| ≤ ε₁ := by
        rw [abs_mul, hD₁_abs x, mul_one, abs_sub_comm]; exact hφt_err x
      have hterm2 : |(φt : Euc (Fin n) → ℝ) x * (D₁ x - θ (g₀ x))| ≤
          (max Mφ 0 + 1) * (Real.pi / 2) * ‖D₁ x - g₀ x‖ := by
        rw [abs_mul, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul (hφt_abs x) ?_ (abs_nonneg _) (by positivity)
        have hl := hθ_lip.dist_le_mul (D₁ x) (g₀ x)
        rwa [Real.coe_toNNReal _ (half_pos Real.pi_pos).le, Real.dist_eq, Real.dist_eq,
          hθ_fix (hD₁_abs x)] at hl
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hint_le : |∫ x, (φ x * D₁ x - ψ x) * D₁ x ∂ν.variation| ≤
        ν.variation.real univ * ε₁ +
          (max Mφ 0 + 1) * (Real.pi / 2) * ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((integral_mono hsub_int.norm hrhs_int hpt).trans_eq ?_)
      rw [integral_add (integrable_const ε₁) hdg_int, integral_const, smul_eq_mul,
        integral_const_mul]
    have hv_le : 3 * ν.variation.real univ ≤ C₁ := by
      dsimp [C₁]; linarith [measureReal_nonneg (μ := m) (s := univ)]
    have h1 : ν.variation.real univ * ε₁ ≤ η / 3 := by
      calc ν.variation.real univ * ε₁ ≤ ν.variation.real univ * (η / C₁) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg
        _ = (3 * ν.variation.real univ / C₁) * (η / 3) := by ring
        _ ≤ 1 * (η / 3) := mul_le_mul_of_nonneg_right ((div_le_one hC₁).mpr hv_le) (by positivity)
        _ = η / 3 := one_mul _
    have h2 : (max Mφ 0 + 1) * (Real.pi / 2) * ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation ≤ η / 3 := by
      calc (max Mφ 0 + 1) * (Real.pi / 2) * ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation
          ≤ (max Mφ 0 + 1) * (Real.pi / 2) * (η / C₂) :=
            mul_le_mul_of_nonneg_left hnorm_sub_int (by positivity)
        _ ≤ (max Mφ 0 + 1) * (Real.pi + 1) * (η / C₂) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith [Real.pi_pos]) (by positivity))
              (by positivity)
        _ = η / 3 := by dsimp [C₂]; field_simp [hC₂.ne']
    linarith
  have hsplit : ∫ᵛ x, (φ x * D₁ x) ∂[mulRR; ν] =
      ∫ᵛ x, ψ x ∂[mulRR; ν] + ∫ᵛ x, (φ x * D₁ x - ψ x) ∂[mulRR; ν] := by
    have hψi : ν.Integrable ψ := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_hc
    have hsubi : ν.Integrable (fun x ↦ φ x * D₁ x - ψ x) := hφD_int.sub hψi
    have hadd := VectorMeasure.integral_fun_add (B := mulRR) hψi hsubi
    have heq1 : (fun x ↦ ψ x + (φ x * D₁ x - ψ x)) = fun x ↦ φ x * D₁ x := funext fun _ ↦ by ring
    rw [heq1] at hadd; exact hadd
  rw [hlhs_eq, hsplit]
  linarith [le_abs_self (∫ᵛ x, ψ x ∂[mulRR; ν]), le_abs_self (∫ᵛ x, (φ x * D₁ x - ψ x) ∂[mulRR; ν]),
    hψ_bound, hrem_bound]

/-- Extended measure-representation criterion on arbitrary open $U \subseteq \Omega$: if
`collarLimInf (extendedFrontierDistPairing Ω F U).variation U < ⊤`, then the extended normal trace
on $\partial U$ is represented by a unique signed Borel measure $\nu$. -/
theorem existsUnique_hasExtendedNormalTraceMeasure_of_collarLimInf_lt_top
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    (hlim : collarLimInf (extendedFrontierDistPairing Ω F U).variation U < ⊤) :
    ∃! ν : SignM n, HasExtendedNormalTraceMeasure Ω F U ν := by
  let μp := extendedFrontierDistPairing Ω F U
  let L : ℝ≥0∞ := collarLimInf μp.variation U
  have hc1_bound {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
      (hbdd : ∀ x, |φ x| ≤ 1) :
      ‖normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω
        (isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set _) hφ hcφ))‖ₑ ≤ L := by
    let hbl := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set _) hφ hcφ
    let w := w1pTopOfBoundedLipschitz Ω hbl
    let σ_ε : ℝ → SignM n := fun ε ↦ ε⁻¹ • μp.restrict (U \ closure (parallelSet U ε))
    have ht_enorm : Tendsto (fun ε : ℝ ↦ ‖∫ᵛ x, φ x ∂[mulRR; σ_ε ε]‖ₑ) (𝓝[>] 0)
        (𝓝 ‖normalTraceW1Infty Ω F U w‖ₑ) := by
      refine (continuous_eNorm.tendsto _).comp
        ((tendsto_averaged_collar_extendedFrontierDistPairing Ω hF hU hUΩ w).congr'
          (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_))
      dsimp [σ_ε]; rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]; congr 1
      exact VectorMeasure.setIntegral_congr_fun fun x hx ↦
        w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hbl (hUΩ hx.1)
    rw [← ht_enorm.liminf_eq, show L = collarLimInf μp.variation U from rfl,
      collarLimInf_eq_liminf_sdiff_closure_parallelSet]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcm : MeasurableSet (U \ closure (parallelSet U ε)) :=
      (hU.sdiff isClosed_closure).measurableSet
    have hvar_eq : (σ_ε ε).variation univ =
        ENNReal.ofReal ε⁻¹ * μp.variation (U \ closure (parallelSet U ε)) := by
      dsimp [σ_ε]
      rw [VectorMeasure.variation_smul, VectorMeasure.variation_restrict hcm, smul_apply,
        Measure.restrict_apply_univ, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    rw [← hvar_eq]
    have h1 := VectorMeasure.eNorm_integral_le_lintegral_eNorm (B := mulRR) (μ := σ_ε ε) (f := φ)
    refine h1.trans ?_
    have hop : ‖mulRR‖ₑ ≤ 1 := by simp [← ofReal_norm]
    calc ‖mulRR‖ₑ * ∫⁻ x, ‖φ x‖ₑ ∂(σ_ε ε).variation
        ≤ 1 * ∫⁻ _, (1 : ℝ≥0∞) ∂(σ_ε ε).variation :=
          mul_le_mul hop (lintegral_mono fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_one.mpr (hbdd x)) zero_le zero_le
      _ = (σ_ε ε).variation univ := by simp
  have hFU : IsExtendedDivMeasure univ (F.restrict U) := by
    refine isExtendedDivMeasure_iff.mpr ⟨isConcentratedOn_iff.mpr (by simp), ?_⟩
    rw [divTotalVariation_eq_iSup_smooth isOpen_univ]
    refine (iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hcφ ↦ iSup_le fun _ ↦
      iSup_le fun hbφ ↦ ?_).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hlim, measure_lt_top (divMeasure (Ω : Set _) F).variation univ⟩)
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    let hbl := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set _) hφ1 hcφ
    let w := w1pTopOfBoundedLipschitz Ω hbl
    have hanz : anzellottiPairing Ω F w = F.withDensity (gradient φ) (innerSL ℝ) :=
      anzellottiPairing_eq_withDensity_of_contDiff Ω hF hφ1 (value_w1pTopOfBoundedLipschitz_ae Ω
        hbl)
    have hgrad_int : F.Integrable (gradient φ) :=
      ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
        (hφ1.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
        (hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (by
            rw [tsupport]
            exact closure_minimal (fun x hx ↦ by_contra fun hx' ↦
              mem_support.mp hx (by
                simp [(notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq (𝕜 := ℝ)]))
              (isClosed_tsupport φ)))
    have h1 : (anzellottiPairing Ω F w) U = ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict U] := by
      rw [hanz, VectorMeasure.withDensity_apply hgrad_int]
    have h2 : ∫ᵛ x in U, w1pTopRep Ω w x ∂[mulRR; divMeasure (Ω : Set _) F] =
        ∫ᵛ x, φ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U] :=
      VectorMeasure.setIntegral_congr_fun fun x hxU ↦
        w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hbl (hUΩ hxU)
    have htr := normalTraceW1Infty_eq_neg_integral_sub Ω F U w
    rw [h1, h2] at htr
    have heq_g : -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict U] =
        normalTraceW1Infty Ω F U w +
          ∫ᵛ x, φ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U] := by linarith
    have neg_eq : ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict U] =
        -(normalTraceW1Infty Ω F U w +
          ∫ᵛ x, φ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U]) := by linarith
    rw [neg_eq]
    refine (Real.ofReal_le_eNorm _).trans ?_
    rw [eNorm_neg]
    refine eNorm_add_le _ _ |>.trans (add_le_add (hc1_bound hφ1 hcφ hbφ) ?_)
    have hv := VectorMeasure.eNorm_integral_le_lintegral_eNorm (B := mulRR)
      (μ := (divMeasure (Ω : Set _) F).restrict U) (f := φ)
    have hop : ‖mulRR‖ₑ ≤ 1 := by simp [← ofReal_norm]
    refine hv.trans ?_
    calc ‖mulRR‖ₑ * ∫⁻ x, ‖φ x‖ₑ ∂((divMeasure (Ω : Set _) F).restrict U).variation
        ≤ 1 * ∫⁻ _, (1 : ℝ≥0∞) ∂((divMeasure (Ω : Set _) F).restrict U).variation :=
          mul_le_mul hop (lintegral_mono fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.mpr (hbφ x))
            zero_le zero_le
      _ ≤ (divMeasure (Ω : Set _) F).variation univ := by
          rw [one_mul, lintegral_one, VectorMeasure.variation_restrict hU.measurableSet,
            Measure.restrict_apply_univ]
          exact measure_mono (subset_univ U)
  let ν := divMeasure univ (F.restrict U) - (divMeasure (Ω : Set _) F).restrict U
  have hν : HasExtendedNormalTraceMeasure Ω F U ν :=
    (hasExtendedNormalTraceMeasure_iff_eq_divMeasure_univ_sub Ω hF hU hUΩ).mpr ⟨hFU, rfl⟩
  exact ⟨ν, hν, fun ν' hν' ↦ hν'.unique hν⟩

/-- On every $U \in \overline{\mathcal{O}}_\mu$ with $|\mathbf{F}| \le \mu$, the extended normal
trace of $\mathbf{F}$ on $\partial U$ is represented by a unique signed Borel measure. -/
theorem existsUnique_hasExtendedNormalTraceMeasure_of_mem_extendedAdaptedOpenClass
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {μ : Measure (Euc (Fin n))} (hFμ : F.variation ≤ μ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass (Ω : Set (Euc (Fin n))) μ) :
    ∃! ν : SignM n, HasExtendedNormalTraceMeasure Ω F U ν := by
  obtain ⟨hU_open, hUΩ, hlim_μ⟩ := mem_extendedAdaptedOpenClass_iff_collarLimInf.mp hU
  have hvar_le : (extendedFrontierDistPairing Ω F U).variation ≤ μ :=
    (variation_extendedFrontierDistPairing_le Ω hF hU_open hUΩ).trans
      (Measure.restrict_le_self.trans hFμ)
  exact existsUnique_hasExtendedNormalTraceMeasure_of_collarLimInf_lt_top Ω hF hU_open hUΩ
    ((collarLimInf_mono hvar_le U).trans_lt hlim_μ)

/-- Total-variation bound `ν.variation ≤ ν_μ` against every global collar weak-* limit `ν_μ` of
$U \in \overline{\mathcal{O}}_\mu$. -/
theorem variation_le_of_hasExtendedNormalTraceMeasure_of_isCollarWeakStarLimit
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hFμ : F.variation ≤ μ)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {ν : SignM n}
    (hν : HasExtendedNormalTraceMeasure Ω F U ν) {ν_μ : Measure (Euc (Fin n))}
    (hνμ : IsCollarWeakStarLimit univ μ U ν_μ) :
    ν.variation ≤ ν_μ := by
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hνμ
  obtain ⟨_, hν_eq⟩ := hasExtendedNormalTraceMeasure_iff.mp hν
  let _ := hweak.isFiniteMeasure
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Eventually.of_forall fun k ↦ mem_Ioi.mpr (hε_pos k))
  refine variation_le_of_forall_c1_univ_abs_integral_le fun φ hφ hcφ ↦ ?_
  let hlip := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set _) hφ hcφ
  let u := w1pTopOfBoundedLipschitz Ω hlip
  let σ : ℕ → SignM n := fun k ↦
    (ε k)⁻¹ • (extendedFrontierDistPairing Ω F U).restrict (U \ closure (parallelSet U (ε k)))
  have ht_lhs : Tendsto (fun k ↦ |∫ᵛ x, φ x ∂[mulRR; σ k]|) atTop
      (𝓝 |∫ᵛ x, φ x ∂[mulRR; ν]|) := by
    rw [← hν_eq φ hφ hcφ]
    refine (continuous_abs.tendsto _).comp
      (((tendsto_averaged_collar_extendedFrontierDistPairing Ω hF hU hUΩ u).comp hε_gt).congr
        fun k ↦ ?_)
    dsimp [σ]
    rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
    congr 1
    exact VectorMeasure.setIntegral_congr_fun fun x hx ↦
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hlip (hUΩ hx.1)
  have ht_rhs : Tendsto (fun k ↦ ∫ x, |φ x| ∂(collarScaledMeasure univ μ U (ε k))) atTop
      (𝓝 (∫ x, |φ x| ∂ν_μ)) :=
    hweak.tendsto_integral hφ.continuous.abs hcφ.abs (subset_univ _)
  refine le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall fun k ↦ ?_)
  have hcm : MeasurableSet (U \ closure (parallelSet U (ε k))) :=
    (hU.sdiff isClosed_closure).measurableSet
  have hvar_le : (σ k).variation ≤ collarScaledMeasure univ μ U (ε k) := by
    dsimp [σ]
    rw [VectorMeasure.variation_smul, VectorMeasure.variation_restrict hcm, collarScaledMeasure_def,
      univ_inter]
    have hsc : (‖(ε k)⁻¹‖₊ : ℝ≥0∞) = ENNReal.ofReal (ε k)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos k).le)]
    refine Measure.le_intro fun B _ _ ↦ ?_
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, hsc]
    exact mul_le_mul_of_nonneg_left
      ((Measure.restrict_mono subset_rfl
        ((variation_extendedFrontierDistPairing_le Ω hF hU hUΩ).trans
          (Measure.restrict_le_self.trans hFμ))) B) zero_le
  have hfin_col : IsFiniteMeasure (collarScaledMeasure univ μ U (ε k)) := by
    refine ⟨?_⟩
    rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hint_norm : |∫ᵛ x, φ x ∂[mulRR; σ k]| ≤ ∫ x, |φ x| ∂(σ k).variation := by
    have h1 := VectorMeasure.norm_integral_le_integral_norm (B := mulRR) (μ := σ k) (f := φ)
    have hmul : ‖mulRR‖ ≤ 1 := by simp
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans
      ((mul_le_mul_of_nonneg_right hmul (integral_nonneg fun _ ↦ abs_nonneg _)).trans_eq
      (one_mul _))
  exact hint_norm.trans (integral_mono_measure hvar_le (ae_of_all _ fun _ ↦ abs_nonneg _)
    (hφ.continuous.abs.integrable_of_hasCompactSupport hcφ.abs))

/-- **Extended normal-trace Cauchy flux** (Equations (10.10)–(10.11),
`\label{eq:extended_globalrecovery}`, `\label{eq:extended_localrecovery}`): evaluates the extended
normal-trace measure `ν S` when `∃ ν, HasExtendedNormalTraceMeasure Ω F U ν`, else returns
$\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial U}$ when `S = frontier U` and `0`
otherwise. -/
noncomputable def extendedNormalTraceCauchyFlux (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U S : Set (Euc (Fin n))) : ℝ := by
  classical
  exact if h : ∃ ν : SignM n, HasExtendedNormalTraceMeasure Ω F U ν then
    h.choose S
  else if S = frontier U then
    normalTraceW1Infty Ω F U (w1pTopOne Ω)
  else 0

theorem extendedNormalTraceCauchyFlux_def (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U S : Set (Euc (Fin n))) :
    extendedNormalTraceCauchyFlux Ω F U S =
      (by
        classical
        exact if h : ∃ ν : SignM n, HasExtendedNormalTraceMeasure Ω F U ν then
          h.choose S
        else if S = frontier U then
          normalTraceW1Infty Ω F U (w1pTopOne Ω)
        else 0) := (rfl)

theorem extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure
    (Ω : Opens (Euc (Fin n))) {F : VecM n} {U S : Set (Euc (Fin n))} {ν : SignM n}
    (hν : HasExtendedNormalTraceMeasure Ω F U ν) :
    extendedNormalTraceCauchyFlux Ω F U S = ν S := by
  classical
  rw [extendedNormalTraceCauchyFlux_def, dite_eq_left ⟨ν, hν⟩]
  exact congrArg (fun τ : SignM n ↦ τ S) ((⟨ν, hν⟩ : ∃ τ, _).choose_spec.unique hν)

theorem extendedNormalTraceCauchyFlux_frontier_eq_normalTraceW1Infty (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    extendedNormalTraceCauchyFlux Ω F U (frontier U) = normalTraceW1Infty Ω F U (w1pTopOne Ω) := by
  classical
  rw [extendedNormalTraceCauchyFlux_def]
  by_cases h : ∃ ν : SignM n, HasExtendedNormalTraceMeasure Ω F U ν
  · rw [dite_eq_left h]
    obtain ⟨ν, hν⟩ := h
    have huniq : (⟨ν, hν⟩ : ∃ τ, _).choose = ν := (⟨ν, hν⟩ : ∃ τ, _).choose_spec.unique hν
    rw [huniq, (extendedNormalTraceMeasure_apply_frontier_eq_neg_divMeasure Ω hF hU hUΩ hν).1,
      normalTraceW1Infty_w1pTopOne Ω hF U]
  · rw [dite_eq_right h, ite_eq_left rfl]

theorem extendedNormalTraceCauchyFlux_frontier (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    extendedNormalTraceCauchyFlux Ω F U (frontier U) =
      -(divMeasure (Ω : Set (Euc (Fin n))) F) U := by
  rw [extendedNormalTraceCauchyFlux_frontier_eq_normalTraceW1Infty Ω hF hU hUΩ,
    normalTraceW1Infty_w1pTopOne Ω hF U]

/-- On open $U \Subset \Omega$, `extendedNormalTraceCauchyFlux` coincides identically with
`normalTraceCauchyFlux`. -/
theorem extendedNormalTraceCauchyFlux_eq_normalTraceCauchyFlux_of_isCompactlyContained
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) (S : Set (Euc (Fin n))) :
    extendedNormalTraceCauchyFlux Ω F U S = normalTraceCauchyFlux Ω F U S := by
  classical
  have hiff : ∀ ν : SignM n,
      HasExtendedNormalTraceMeasure Ω F U ν ↔ HasNormalTraceMeasure (Ω : Set _) F U ν :=
    fun ν ↦ hasExtendedNormalTraceMeasure_iff_hasNormalTraceMeasure Ω hF hU hUΩ
  by_cases hex : ∃ ν : SignM n, HasNormalTraceMeasure (Ω : Set _) F U ν
  · obtain ⟨ν, hν⟩ := hex
    rw [normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν,
      extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω ((hiff ν).mpr hν)]
  · have hex' : ¬ ∃ ν : SignM n, HasExtendedNormalTraceMeasure Ω F U ν :=
      fun ⟨ν, hν⟩ ↦ hex ⟨ν, (hiff ν).mp hν⟩
    rw [extendedNormalTraceCauchyFlux_def, normalTraceCauchyFlux_def,
      dite_eq_right hex', dite_eq_right hex]

/-- **Sufficiency direction of Theorem 10.7 (`main.tex` lines 4679–4680, 4722–4724)**: every
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ with $|\mathbf{F}| \le \mu$ defines an
extended Cauchy flux via `extendedNormalTraceCauchyFlux Ω F`. -/
theorem isExtendedCauchyFlux_extendedNormalTraceCauchyFlux (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ (Ω : Set (Euc (Fin n))))
    (hFμ : F.variation ≤ μ) :
    IsExtendedCauchyFlux (Ω : Set (Euc (Fin n))) (-divMeasure (Ω : Set (Euc (Fin n))) F) μ
      (extendedNormalTraceCauchyFlux Ω F) := by
  refine isExtendedCauchyFlux_iff.mpr ⟨Ω.isOpen, (isConcentratedOn_divMeasure _ _).neg, hμ_conc,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro U hU hUΩ
    rw [_root_.neg_apply]; exact extendedNormalTraceCauchyFlux_frontier Ω hF hU hUΩ
  · intro U hU S T hS hT _ _ hdisj
    obtain ⟨ν, hν, -⟩ :=
      existsUnique_hasExtendedNormalTraceMeasure_of_mem_extendedAdaptedOpenClass Ω hF hFμ hU
    rw [extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω hν,
      extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω hν,
      extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω hν,
      ν.of_union hdisj hS hT]
  · intro U hU V hV A hA heq
    obtain ⟨νU, hνU, -⟩ :=
      existsUnique_hasExtendedNormalTraceMeasure_of_mem_extendedAdaptedOpenClass Ω hF hFμ hU
    obtain ⟨νV, hνV, -⟩ :=
      existsUnique_hasExtendedNormalTraceMeasure_of_mem_extendedAdaptedOpenClass Ω hF hFμ hV
    have hres := (extendedNormalTraceMeasure_restrict_inter_frontier_eq Ω hF
      (mem_extendedAdaptedOpenClass.mp hU).1.measurableSet
      (mem_extendedAdaptedOpenClass.mp hV).1.measurableSet hA
      (by rwa [inter_comm U A, inter_comm V A]) hνU hνV).2
    have heval := congrArg (fun τ : SignM n ↦ τ univ) hres
    rw [VectorMeasure.restrict_apply _ (isClosed_frontier.measurableSet.inter hA.measurableSet)
        MeasurableSet.univ,
      VectorMeasure.restrict_apply _ (isClosed_frontier.measurableSet.inter hA.measurableSet)
        MeasurableSet.univ, univ_inter, univ_inter, inter_comm (frontier U) A,
      inter_comm (frontier V) A] at heval
    rw [extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω hνU,
      extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω hνV, heval]
  · intro U hU ν_μ hνμ S _ _
    obtain ⟨ν, hν, -⟩ :=
      existsUnique_hasExtendedNormalTraceMeasure_of_mem_extendedAdaptedOpenClass Ω hF hFμ hU
    have hvar := variation_le_of_hasExtendedNormalTraceMeasure_of_isCollarWeakStarLimit Ω hF hFμ
      (mem_extendedAdaptedOpenClass.mp hU).1 (mem_extendedAdaptedOpenClass.mp hU).2.1 hν hνμ
    let _ := hνμ.isFiniteMeasure
    rw [extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω hν]
    have h1 := ENNReal.toReal_mono (measure_ne_top ν_μ S)
      ((ν.eNorm_measure_le_variation S).trans (hvar S))
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1

theorem extendedDomainCauchyFluxMeasure_extendedNormalTraceCauchyFlux (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {μ : Measure (Euc (Fin n))}
    [IsFiniteMeasure μ] (hμ_conc : IsMeasureConcentratedOn μ (Ω : Set (Euc (Fin n))))
    (hFμ : F.variation ≤ μ) {U : Set (Euc (Fin n))}
    (hU : U ∈ extendedAdaptedOpenClass (Ω : Set (Euc (Fin n))) μ) {ν : SignM n}
    (hν : HasExtendedNormalTraceMeasure Ω F U ν) :
    extendedDomainCauchyFluxMeasure (Ω : Set (Euc (Fin n)))
      (extendedNormalTraceCauchyFlux Ω F) U = ν := by
  have hℱ := isExtendedCauchyFlux_extendedNormalTraceCauchyFlux Ω hF hμ_conc hFμ
  ext B hB
  rw [extendedDomainCauchyFluxMeasure_apply_eq_inter_frontier hℱ hU hB,
    extendedNormalTraceCauchyFlux_eq_of_hasExtendedNormalTraceMeasure Ω hν]
  have hfr : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have h0 : ν (B \ frontier U) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hfr.compl).mp
      (isConcentratedOn_iff.mp (hasExtendedNormalTraceMeasure_iff.mp hν).1)
      (B \ frontier U) (fun _ hx ↦ hx.2) (hB.diff hfr)
  conv_rhs => rw [← Set.inter_union_sdiff B (frontier U)]
  rw [ν.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.inter hfr)
    (hB.diff hfr), h0, add_zero]

end ExtendedSufficiency

end Papers.arxiv_2410_09214
