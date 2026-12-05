module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Shared Definitions for Euler Capital Allocation

This module defines cash-flow risk measure axioms (monotonicity, subadditivity, positive
homogeneity, translation invariance, law invariance, and coherence), connects them to the
loss-convention risk measure predicates in `PaperLib.Probability.Decision.RiskMeasure`,
and introduces Euler capital allocation, Return on Risk-Adjusted Capital (RORAC),
RORAC compatibility, and cash-flow Value-at-Risk and Expected Shortfall.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_00606

section PureRiskAxioms

variable {Ω : Type*}

/-- Subadditivity of a risk functional on `V`: `ρ (X + Y) ≤ ρ X + ρ Y` for `X, Y ∈ V`. -/
def IsSubadditive (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X ∈ V, ∀ Y ∈ V, ρ (X + Y) ≤ ρ X + ρ Y

/-- Definitional equality for `IsSubadditive`. -/
lemma isSubadditive_def (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) :
    IsSubadditive V ρ = (∀ X ∈ V, ∀ Y ∈ V, ρ (X + Y) ≤ ρ X + ρ Y) := by
  unfold IsSubadditive; rfl

/-- Pointwise characterization of `IsSubadditive`. -/
@[simp] lemma isSubadditive_iff {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} :
    IsSubadditive V ρ ↔ ∀ X ∈ V, ∀ Y ∈ V, ρ (X + Y) ≤ ρ X + ρ Y := by
  unfold IsSubadditive; exact Iff.rfl

/-- Positive homogeneity of a risk functional on `V`: `ρ (h • X) = h * ρ X` for `X ∈ V`
and `h > 0`. -/
def IsPosHomogeneous (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X ∈ V, ∀ (h : ℝ), 0 < h → ρ (h • X) = h * ρ X

/-- Definitional equality for `IsPosHomogeneous`. -/
lemma isPosHomogeneous_def (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) :
    IsPosHomogeneous V ρ = (∀ X ∈ V, ∀ (h : ℝ), 0 < h → ρ (h • X) = h * ρ X) := by
  unfold IsPosHomogeneous; rfl

/-- Pointwise characterization of `IsPosHomogeneous`. -/
@[simp] lemma isPosHomogeneous_iff {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} :
    IsPosHomogeneous V ρ ↔ ∀ X ∈ V, ∀ (h : ℝ), 0 < h → ρ (h • X) = h * ρ X := by
  unfold IsPosHomogeneous; exact Iff.rfl

/-- Positive homogeneity on `V` containing `0` implies `ρ 0 = 0`. -/
lemma map_zero_of_isPosHomogeneous {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hpos : IsPosHomogeneous V ρ) (h0 : (0 : Ω → ℝ) ∈ V) : ρ 0 = 0 := by
  have h2 := hpos 0 h0 2 (by norm_num)
  rw [smul_zero] at h2
  linarith

/-- Cash-flow translation invariance on `V`: adding deterministic cash `h` reduces required
capital by `h`, i.e. `ρ (fun ω ↦ X ω + h) = ρ X - h` for `X ∈ V`. -/
def IsCashFlowTranslationInvariant (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X ∈ V, ∀ (h : ℝ), ρ (fun ω ↦ X ω + h) = ρ X - h

/-- Definitional equality for `IsCashFlowTranslationInvariant`. -/
lemma isCashFlowTranslationInvariant_def (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) :
    IsCashFlowTranslationInvariant V ρ =
      (∀ X ∈ V, ∀ (h : ℝ), ρ (fun ω ↦ X ω + h) = ρ X - h) := by
  unfold IsCashFlowTranslationInvariant; rfl

/-- Pointwise characterization of `IsCashFlowTranslationInvariant`. -/
@[simp] lemma isCashFlowTranslationInvariant_iff {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} :
    IsCashFlowTranslationInvariant V ρ ↔
      ∀ X ∈ V, ∀ (h : ℝ), ρ (fun ω ↦ X ω + h) = ρ X - h := by
  unfold IsCashFlowTranslationInvariant; exact Iff.rfl

/-- Loss-convention risk functional induced by a cash-flow risk functional `ρ` via
`ρ_loss L = ρ (-L)`. -/
def toLossRiskMeasure (ρ : (Ω → ℝ) → ℝ) (L : Ω → ℝ) : ℝ := ρ (-L)

/-- Definitional equality for `toLossRiskMeasure`. -/
lemma toLossRiskMeasure_def (ρ : (Ω → ℝ) → ℝ) :
    toLossRiskMeasure ρ = fun L ↦ ρ (-L) := by
  unfold toLossRiskMeasure; rfl

/-- Pointwise evaluation of `toLossRiskMeasure`. -/
@[simp] lemma toLossRiskMeasure_apply (ρ : (Ω → ℝ) → ℝ) (L : Ω → ℝ) :
    toLossRiskMeasure ρ L = ρ (-L) := by
  unfold toLossRiskMeasure; rfl

end PureRiskAxioms

section MeasurableRiskAxioms

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cash-flow monotonicity on `V`: if `X, Y ∈ V` and `X ≤ Y` `P`-almost everywhere, then
`ρ Y ≤ ρ X`. -/
def IsCashFlowMonotone (P : Measure Ω) (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X ∈ V, ∀ Y ∈ V, X ≤ᵐ[P] Y → ρ Y ≤ ρ X

/-- Definitional equality for `IsCashFlowMonotone`. -/
lemma isCashFlowMonotone_def (P : Measure Ω) (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) :
    IsCashFlowMonotone P V ρ = (∀ X ∈ V, ∀ Y ∈ V, X ≤ᵐ[P] Y → ρ Y ≤ ρ X) := by
  unfold IsCashFlowMonotone; rfl

/-- Pointwise characterization of `IsCashFlowMonotone`. -/
@[simp] lemma isCashFlowMonotone_iff {P : Measure Ω} {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} :
    IsCashFlowMonotone P V ρ ↔ ∀ X ∈ V, ∀ Y ∈ V, X ≤ᵐ[P] Y → ρ Y ≤ ρ X := by
  unfold IsCashFlowMonotone; exact Iff.rfl

/-- Law invariance on `V`: if `X, Y ∈ V` have identical cumulative distribution functions under
`P`, then `ρ X = ρ Y`. -/
def IsLawInvariant (P : Measure Ω) (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X ∈ V, ∀ Y ∈ V, (∀ z : ℝ, P.real {ω | X ω ≤ z} = P.real {ω | Y ω ≤ z}) → ρ X = ρ Y

/-- Definitional equality for `IsLawInvariant`. -/
lemma isLawInvariant_def (P : Measure Ω) (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) :
    IsLawInvariant P V ρ =
      (∀ X ∈ V, ∀ Y ∈ V,
        (∀ z : ℝ, P.real {ω | X ω ≤ z} = P.real {ω | Y ω ≤ z}) → ρ X = ρ Y) := by
  unfold IsLawInvariant; rfl

/-- Pointwise characterization of `IsLawInvariant`. -/
@[simp] lemma isLawInvariant_iff {P : Measure Ω} {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} :
    IsLawInvariant P V ρ ↔
      ∀ X ∈ V, ∀ Y ∈ V, (∀ z : ℝ, P.real {ω | X ω ≤ z} = P.real {ω | Y ω ≤ z}) → ρ X = ρ Y := by
  unfold IsLawInvariant; exact Iff.rfl

/-- Coherent risk measure in the cash-flow convention on `V` (Section 2): monotone, subadditive,
positively homogeneous, and translation invariant on `V`. -/
def IsCashFlowCoherent (P : Measure Ω) (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  IsCashFlowMonotone P V ρ ∧ IsSubadditive V ρ ∧ IsPosHomogeneous V ρ ∧
    IsCashFlowTranslationInvariant V ρ

/-- Definitional equality for `IsCashFlowCoherent`. -/
lemma isCashFlowCoherent_def (P : Measure Ω) (V : Set (Ω → ℝ)) (ρ : (Ω → ℝ) → ℝ) :
    IsCashFlowCoherent P V ρ = (IsCashFlowMonotone P V ρ ∧ IsSubadditive V ρ ∧
      IsPosHomogeneous V ρ ∧ IsCashFlowTranslationInvariant V ρ) := by
  unfold IsCashFlowCoherent; rfl

/-- Pointwise characterization of `IsCashFlowCoherent`. -/
@[simp] lemma isCashFlowCoherent_iff {P : Measure Ω} {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} :
    IsCashFlowCoherent P V ρ ↔ IsCashFlowMonotone P V ρ ∧ IsSubadditive V ρ ∧
      IsPosHomogeneous V ρ ∧ IsCashFlowTranslationInvariant V ρ := by
  unfold IsCashFlowCoherent; exact Iff.rfl

/-- A cash-flow coherent risk functional `ρ` on `Set.univ` induces a coherent risk measure
in the loss convention of `ProbabilityTheory.IsCoherentRiskMeasure`. -/
theorem isCoherentRiskMeasure_toLossRiskMeasure {P : Measure Ω} {ρ : (Ω → ℝ) → ℝ}
    (hρ : IsCashFlowCoherent P Set.univ ρ) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Ω → ℝ) (toLossRiskMeasure ρ) := by
  rcases hρ with ⟨hmono, hsub, hpos, htrans⟩
  have h0 : ρ 0 = 0 := map_zero_of_isPosHomogeneous hpos (Set.mem_univ _)
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun L₁ L₂ hL ↦ hmono (-L₂) (Set.mem_univ _) (-L₁) (Set.mem_univ _)
    (Filter.Eventually.of_forall fun ω ↦ neg_le_neg (hL ω)), fun L c ↦ ?_⟩,
    fun c hc L ↦ ?_, fun L₁ L₂ ↦ ?_⟩
  · simp only [toLossRiskMeasure_apply]
    have hneg : -(L + c • (1 : Ω → ℝ)) = fun ω ↦ (-L) ω + -c := by
      ext ω; simp [add_comm]
    rw [hneg, htrans (-L) (Set.mem_univ _) (-c), sub_neg_eq_add]
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp [h0]
    · simp only [toLossRiskMeasure_apply]
      have hsmul : -(c • L) = c • -L := by ext ω; simp
      rw [hsmul]
      exact hpos (-L) (Set.mem_univ _) c hc_pos
  · simp only [toLossRiskMeasure_apply, neg_add]
    exact hsub (-L₁) (Set.mem_univ _) (-L₂) (Set.mem_univ _)

end MeasurableRiskAxioms

section PortfolioAndEuler

variable {Ω : Type*} {ι : Type*} [Fintype ι]

/-- Aggregate portfolio cash flow `X = ∑ i, X i`. -/
def portfolio (X : ι → Ω → ℝ) : Ω → ℝ := fun ω ↦ ∑ i, X i ω

/-- Definitional equality for `portfolio`. -/
lemma portfolio_def (X : ι → Ω → ℝ) : portfolio X = fun ω ↦ ∑ i, X i ω := by
  unfold portfolio; rfl

/-- Pointwise evaluation of `portfolio`. -/
@[simp] lemma portfolio_apply (X : ι → Ω → ℝ) (ω : Ω) : portfolio X ω = ∑ i, X i ω := by
  unfold portfolio; rfl

/-- Weighted portfolio risk `f(u) = ρ(∑ i, u i * X i)` as a function of weight vector `u`. -/
noncomputable def portfolioRisk (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (u : ι → ℝ) : ℝ :=
  ρ (fun ω ↦ ∑ i, u i * X i ω)

/-- Definitional equality for `portfolioRisk`. -/
lemma portfolioRisk_def (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) :
    portfolioRisk ρ X = fun u ↦ ρ (fun ω ↦ ∑ i, u i * X i ω) := by
  unfold portfolioRisk; rfl

/-- Pointwise evaluation of `portfolioRisk`. -/
@[simp] lemma portfolioRisk_apply (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (u : ι → ℝ) :
    portfolioRisk ρ X u = ρ (fun ω ↦ ∑ i, u i * X i ω) := by
  unfold portfolioRisk; rfl

/-- At unit weights `u = fun _ ↦ 1`, `portfolioRisk ρ X` equals `ρ (portfolio X)`. -/
lemma portfolioRisk_one (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) :
    portfolioRisk ρ X (fun _ ↦ 1) = ρ (portfolio X) := by
  simp [portfolioRisk_apply, portfolio_def]

/-- Euler capital allocation `ρ(Xᵢ, X) = ∂f/∂uᵢ (1, ..., 1)` via the Fréchet derivative of
`portfolioRisk ρ X` in direction `Pi.single i 1`. -/
noncomputable def eulerAllocation [DecidableEq ι] (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (i : ι) : ℝ :=
  fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) (Pi.single i 1)

/-- Definitional equality for `eulerAllocation`. -/
lemma eulerAllocation_def [DecidableEq ι] (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (i : ι) :
    eulerAllocation ρ X i = fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) (Pi.single i 1) := by
  unfold eulerAllocation; rfl

/-- Pointwise evaluation of `eulerAllocation`. -/
@[simp] lemma eulerAllocation_apply [DecidableEq ι] (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (i : ι) :
    eulerAllocation ρ X i = fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) (Pi.single i 1) := by
  unfold eulerAllocation; rfl

/-- Directional Euler capital allocation to a subportfolio weight direction `v : ι → ℝ`. -/
noncomputable def eulerAllocationDir (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (v : ι → ℝ) : ℝ :=
  fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) v

/-- Definitional equality for `eulerAllocationDir`. -/
lemma eulerAllocationDir_def (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (v : ι → ℝ) :
    eulerAllocationDir ρ X v = fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) v := by
  unfold eulerAllocationDir; rfl

/-- Pointwise evaluation of `eulerAllocationDir`. -/
@[simp] lemma eulerAllocationDir_apply (ρ : (Ω → ℝ) → ℝ) (X : ι → Ω → ℝ) (v : ι → ℝ) :
    eulerAllocationDir ρ X v = fderiv ℝ (portfolioRisk ρ X) (fun _ ↦ 1) v := by
  unfold eulerAllocationDir; rfl

end PortfolioAndEuler

section RoracDefs

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- Portfolio Return on Risk-Adjusted Capital `RORAC(X) = E[X] / ρ(X)`. -/
noncomputable def portfolioRorac (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω ∂P) / ρ X

/-- Definitional equality for `portfolioRorac`. -/
lemma portfolioRorac_def (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) (X : Ω → ℝ) :
    portfolioRorac P ρ X = (∫ ω, X ω ∂P) / ρ X := by
  unfold portfolioRorac; rfl

/-- Pointwise evaluation of `portfolioRorac`. -/
@[simp] lemma portfolioRorac_apply (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) (X : Ω → ℝ) :
    portfolioRorac P ρ X = (∫ ω, X ω ∂P) / ρ X := by
  unfold portfolioRorac; rfl

/-- Asset Return on Risk-Adjusted Capital `RORAC(Xᵢ, X) = E[Xᵢ] / alloc(X, i)` relative to
capital allocation rule `alloc`. -/
noncomputable def allocatedRorac (P : Measure Ω) (alloc : (ι → Ω → ℝ) → ι → ℝ)
    (X : ι → Ω → ℝ) (i : ι) : ℝ :=
  (∫ ω, X i ω ∂P) / alloc X i

/-- Definitional equality for `allocatedRorac`. -/
lemma allocatedRorac_def (P : Measure Ω) (alloc : (ι → Ω → ℝ) → ι → ℝ)
    (X : ι → Ω → ℝ) (i : ι) :
    allocatedRorac P alloc X i = (∫ ω, X i ω ∂P) / alloc X i := by
  unfold allocatedRorac; rfl

/-- Pointwise evaluation of `allocatedRorac`. -/
@[simp] lemma allocatedRorac_apply (P : Measure Ω) (alloc : (ι → Ω → ℝ) → ι → ℝ)
    (X : ι → Ω → ℝ) (i : ι) :
    allocatedRorac P alloc X i = (∫ ω, X i ω ∂P) / alloc X i := by
  unfold allocatedRorac; rfl

/-- RORAC compatibility (Tasche, Section 2): if asset `i` has strictly higher allocated RORAC
than the portfolio, then sufficiently small positive additions `h • X i` strictly increase the
portfolio RORAC. -/
def IsRoracCompatible [Fintype ι] (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ)
    (alloc : (ι → Ω → ℝ) → ι → ℝ) (X : ι → Ω → ℝ) (i : ι) : Prop :=
  portfolioRorac P ρ (portfolio X) < allocatedRorac P alloc X i →
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      portfolioRorac P ρ (portfolio X) < portfolioRorac P ρ (portfolio X + h • X i)

/-- Definitional equality for `IsRoracCompatible`. -/
lemma isRoracCompatible_def [Fintype ι] (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ)
    (alloc : (ι → Ω → ℝ) → ι → ℝ) (X : ι → Ω → ℝ) (i : ι) :
    IsRoracCompatible P ρ alloc X i =
      (portfolioRorac P ρ (portfolio X) < allocatedRorac P alloc X i →
        ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε,
          portfolioRorac P ρ (portfolio X) < portfolioRorac P ρ (portfolio X + h • X i)) := by
  unfold IsRoracCompatible; rfl

/-- Pointwise characterization of `IsRoracCompatible`. -/
@[simp] lemma isRoracCompatible_iff [Fintype ι] {P : Measure Ω} {ρ : (Ω → ℝ) → ℝ}
    {alloc : (ι → Ω → ℝ) → ι → ℝ} {X : ι → Ω → ℝ} {i : ι} :
    IsRoracCompatible P ρ alloc X i ↔
      (portfolioRorac P ρ (portfolio X) < allocatedRorac P alloc X i →
        ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo (0 : ℝ) ε,
          portfolioRorac P ρ (portfolio X) < portfolioRorac P ρ (portfolio X + h • X i)) := by
  unfold IsRoracCompatible; exact Iff.rfl

end RoracDefs

section CashFlowTailRisks

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cash-flow Value-at-Risk `VaR_α(X) = q_α(-X)` defined via the canonical loss-convention
`ProbabilityTheory.rvValueAtRisk P α (-X)`. -/
noncomputable def cashFlowVaR (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvValueAtRisk P α (-X)

/-- Definitional equality for `cashFlowVaR`. -/
lemma cashFlowVaR_def (P : Measure Ω) (α : ℝ) :
    cashFlowVaR P α = fun X ↦ ProbabilityTheory.rvValueAtRisk P α (-X) := by
  unfold cashFlowVaR; rfl

/-- Pointwise evaluation of `cashFlowVaR`. -/
@[simp] lemma cashFlowVaR_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cashFlowVaR P α X = ProbabilityTheory.rvValueAtRisk P α (-X) := by
  unfold cashFlowVaR; rfl

/-- Cash-flow Expected Shortfall `ES_α(X)` defined via the canonical loss-convention
`ProbabilityTheory.rvExpectedShortfall P α (-X)`. -/
noncomputable def cashFlowES (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvExpectedShortfall P α (-X)

/-- Definitional equality for `cashFlowES`. -/
lemma cashFlowES_def (P : Measure Ω) (α : ℝ) :
    cashFlowES P α = fun X ↦ ProbabilityTheory.rvExpectedShortfall P α (-X) := by
  unfold cashFlowES; rfl

/-- Pointwise evaluation of `cashFlowES`. -/
@[simp] lemma cashFlowES_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cashFlowES P α X = ProbabilityTheory.rvExpectedShortfall P α (-X) := by
  unfold cashFlowES; rfl

end CashFlowTailRisks

end Papers.arxiv_2405_00606
