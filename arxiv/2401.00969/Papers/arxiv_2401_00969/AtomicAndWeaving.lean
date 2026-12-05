module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi, and
   Choonkil Park, "Weaving continuous generalized frames for operators", arXiv:2401.00969 (v1),
   https://arxiv.org/abs/2401.00969v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ContinuousFrame.Basic
public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.Analysis.ContinuousFrame.DirectIntegral
public import PaperLib.Analysis.ContinuousFrame.Operators
public import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# Atomic $g$-Families and Weaving Continuous $L$-$g$-Frames

Formalization of Definitions 2.1–2.4, Theorem 2.5, Lemma 2.6, Proposition 2.7, and
Theorem 2.8(1)–(2) of Hafida Massit, Mohamed Rossafi, and Choonkil Park, *"Weaving continuous
generalized frames for operators"* (`arXiv:2401.00969v1`).

## Main declarations

- Atomic $g$-families & weaving predicates (`Papers.arxiv_2401_00969`):
  `IsAtomicGFamily`, `isAtomicGFamily_def`, `isAtomicGFamily_iff`,
  `IsWovenContinuousGFrameWithBounds`, `IsWovenContinuousGFrame`,
  `IsWovenContinuousLGFrameWithBounds`, `IsWovenContinuousLGFrame`,
  `IsWovenAtomicGFamily`, `isWovenAtomicGFamily_def`, `isWovenAtomicGFamily_iff`.
- Weaving from atomic decomposition (`Papers.arxiv_2401_00969`):
  `isWovenContinuousLGFrame_of_isWovenAtomicGFamily`,
  `isContinuousLGFrame_of_isAtomicGFamily`.
- Mixed-operator lower bounds (`Papers.arxiv_2401_00969`):
  `isContinuousLGFrame_of_opNorm_contGMixedFrameCLM_ge`,
  `isContinuousLGFrame_pair_of_opNorm_contGMixedFrameCLM_ge`,
  `isWovenContinuousLGFrame_of_opNorm_mixed_sum_ge`,
  `isWovenContinuousLGFrame_both_of_opNorm_mixed_sum_ge`.
- Direct-sum and pointwise-sum permanence (`Papers.arxiv_2401_00969`):
  `directSumContinuousGFamily`, `isWovenContinuousLGFrameWithBounds_directSum`,
  `isWovenContinuousLGFrame_add_of_mixed_positive`.

## Source correspondence

From `main.tex` (`arXiv:2401.00969v1`):

- Definition 2.1 (lines 142–147): `Papers.arxiv_2401_00969.IsAtomicGFamily`.
- Definition 2.2 (lines 150–158): `Papers.arxiv_2401_00969.IsWovenContinuousGFrameWithBounds`,
  `Papers.arxiv_2401_00969.IsWovenContinuousGFrame`.
- Definition 2.3 (lines 160–167): `Papers.arxiv_2401_00969.IsWovenContinuousLGFrameWithBounds`,
  `Papers.arxiv_2401_00969.IsWovenContinuousLGFrame`.
- Definition 2.4 (lines 173–180): `Papers.arxiv_2401_00969.IsWovenAtomicGFamily`.
- Theorem 2.5 (lines 182–196):
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrame_of_isWovenAtomicGFamily`,
  `Papers.arxiv_2401_00969.isContinuousLGFrame_of_isAtomicGFamily`.
- Lemma 2.6 (lines 207–228):
  `Papers.arxiv_2401_00969.isContinuousLGFrame_of_opNorm_contGMixedFrameCLM_ge` (one-sided
  conclusion for `χ`),
  `Papers.arxiv_2401_00969.isContinuousLGFrame_pair_of_opNorm_contGMixedFrameCLM_ge` (symmetric
  two-sided repair).
- Proposition 2.7 (lines 231–254):
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrame_of_opNorm_mixed_sum_ge` (one-sided conclusion
  for `(χ', ξ')`),
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrame_both_of_opNorm_mixed_sum_ge` (symmetric
  two-sided repair).
- Theorem 2.8(1)–(2) (lines 256–290):
  `Papers.arxiv_2401_00969.directSumContinuousGFamily`,
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_directSum`,
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrame_add_of_mixed_positive`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2401_00969

/-! ### Definitions 2.1–2.4: Atomic $g$-families and woven continuous ($L$-)$g$-frames -/

section Definitions

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- **Definition 2.2**: Two operator families `χ, ξ : ∀ ς : A, H →L[𝕜] K ς` are **`(a, b)`-woven
continuous $g$-frames** over `(A, μ)` if `χ` and `ξ` are continuous $g$-frames, `0 < a ≤ b`, and for
every measurable subset `J ⊆ A` and every `f : H`,
`a * ‖f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2`. -/
def IsWovenContinuousGFrameWithBounds (μ : Measure A) (χ ξ : ∀ ς : A, H →L[𝕜] K ς)
    (a b : ℝ) : Prop :=
  IsContinuousGFrame μ χ ∧ IsContinuousGFrame μ ξ ∧ 0 < a ∧ a ≤ b ∧
    ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
      a * ‖f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ∧
        (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2401_00969.IsWovenContinuousGFrameWithBounds`. -/
theorem isWovenContinuousGFrameWithBounds_def (μ : Measure A) (χ ξ : ∀ ς : A, H →L[𝕜] K ς)
    (a b : ℝ) :
    IsWovenContinuousGFrameWithBounds μ χ ξ a b =
      (IsContinuousGFrame μ χ ∧ IsContinuousGFrame μ ξ ∧ 0 < a ∧ a ≤ b ∧
        ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
          a * ‖f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ∧
            (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2) := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsWovenContinuousGFrameWithBounds`. -/
@[simp, grind =]
theorem isWovenContinuousGFrameWithBounds_iff {μ : Measure A} {χ ξ : ∀ ς : A, H →L[𝕜] K ς}
    {a b : ℝ} :
    IsWovenContinuousGFrameWithBounds μ χ ξ a b ↔
      IsContinuousGFrame μ χ ∧ IsContinuousGFrame μ ξ ∧ 0 < a ∧ a ≤ b ∧
        ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
          a * ‖f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ∧
            (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := Iff.rfl

/-- **Definition 2.2** (existential bounds): `χ` and `ξ` are **woven continuous $g$-frames** over
`(A, μ)` if they are `(a, b)`-woven continuous $g$-frames for some `0 < a ≤ b`. -/
def IsWovenContinuousGFrame (μ : Measure A) (χ ξ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∃ a b, IsWovenContinuousGFrameWithBounds μ χ ξ a b

/-- Definitional equation for `Papers.arxiv_2401_00969.IsWovenContinuousGFrame`. -/
theorem isWovenContinuousGFrame_def (μ : Measure A) (χ ξ : ∀ ς : A, H →L[𝕜] K ς) :
    IsWovenContinuousGFrame μ χ ξ = ∃ a b, IsWovenContinuousGFrameWithBounds μ χ ξ a b := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsWovenContinuousGFrame`. -/
@[simp, grind =]
theorem isWovenContinuousGFrame_iff {μ : Measure A} {χ ξ : ∀ ς : A, H →L[𝕜] K ς} :
    IsWovenContinuousGFrame μ χ ξ ↔ ∃ a b, IsWovenContinuousGFrameWithBounds μ χ ξ a b := Iff.rfl

section CompleteDefs

variable [CompleteSpace H]

/-- **Definition 2.3**: Given `L : H →L[𝕜] H`, two operator families `χ, ξ : ∀ ς : A, H →L[𝕜] K ς`
are **`(a, b)`-woven continuous `L`-$g$-frames** over `(A, μ)` if `χ` and `ξ` are continuous
`L`-$g$-frames, `0 < a ≤ b`, and for every measurable subset `J ⊆ A` and every `f : H`,
`a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2`. -/
def IsWovenContinuousLGFrameWithBounds (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) (a b : ℝ) : Prop :=
  IsContinuousLGFrame μ L χ ∧ IsContinuousLGFrame μ L ξ ∧ 0 < a ∧ a ≤ b ∧
    ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
      a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ∧
        (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2401_00969.IsWovenContinuousLGFrameWithBounds`. -/
theorem isWovenContinuousLGFrameWithBounds_def (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) (a b : ℝ) :
    IsWovenContinuousLGFrameWithBounds μ L χ ξ a b =
      (IsContinuousLGFrame μ L χ ∧ IsContinuousLGFrame μ L ξ ∧ 0 < a ∧ a ≤ b ∧
        ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
          a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ∧
            (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2) := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsWovenContinuousLGFrameWithBounds`. -/
@[simp, grind =]
theorem isWovenContinuousLGFrameWithBounds_iff {μ : Measure A} {L : H →L[𝕜] H}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} :
    IsWovenContinuousLGFrameWithBounds μ L χ ξ a b ↔
      IsContinuousLGFrame μ L χ ∧ IsContinuousLGFrame μ L ξ ∧ 0 < a ∧ a ≤ b ∧
        ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
          a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ∧
            (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2 := Iff.rfl

/-- **Definition 2.3** (existential bounds): `χ` and `ξ` are **woven continuous `L`-$g$-frames**
over `(A, μ)` if they are `(a, b)`-woven continuous `L`-$g$-frames for some `0 < a ≤ b`. -/
def IsWovenContinuousLGFrame (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∃ a b, IsWovenContinuousLGFrameWithBounds μ L χ ξ a b

/-- Definitional equation for `Papers.arxiv_2401_00969.IsWovenContinuousLGFrame`. -/
theorem isWovenContinuousLGFrame_def (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) :
    IsWovenContinuousLGFrame μ L χ ξ = ∃ a b, IsWovenContinuousLGFrameWithBounds μ L χ ξ a b := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsWovenContinuousLGFrame`. -/
@[simp, grind =]
theorem isWovenContinuousLGFrame_iff {μ : Measure A} {L : H →L[𝕜] H}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} :
    IsWovenContinuousLGFrame μ L χ ξ ↔
      ∃ a b, IsWovenContinuousLGFrameWithBounds μ L χ ξ a b := Iff.rfl

/-- Convenience constructor deriving the individual `L`-$g$-frame conditions of `χ` and `ξ` by
evaluating the universal weaving inequality at `J = Set.univ` and `J = ∅`. -/
theorem IsWovenContinuousLGFrameWithBounds.of_universal_bounds {μ : Measure A} {L : H →L[𝕜] H}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ}
    (hχ_int : ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) μ)
    (hξ_int : ∀ f : H, Integrable (fun ς ↦ ‖ξ ς f‖ ^ 2) μ)
    (ha : 0 < a) (hab : a ≤ b)
    (hweave : ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
      a * ‖L.adjoint f‖ ^ 2 ≤ (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ∧
        (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ b * ‖f‖ ^ 2) :
    IsWovenContinuousLGFrameWithBounds μ L χ ξ a b := by
  have hχ : IsContinuousLGFrameWithBounds μ L χ a b := by
    refine ⟨ha, hab, fun f ↦ ⟨hχ_int f, ?_, ?_⟩⟩
    · have h := (hweave MeasurableSet.univ f).1
      simpa only [Measure.restrict_univ, compl_univ, Measure.restrict_empty, integral_zero_measure,
        add_zero] using h
    · have h := (hweave MeasurableSet.univ f).2
      simpa only [Measure.restrict_univ, compl_univ, Measure.restrict_empty, integral_zero_measure,
        add_zero] using h
  have hξ : IsContinuousLGFrameWithBounds μ L ξ a b := by
    refine ⟨ha, hab, fun f ↦ ⟨hξ_int f, ?_, ?_⟩⟩
    · have h := (hweave MeasurableSet.empty f).1
      simpa only [Measure.restrict_empty, integral_zero_measure, compl_empty,
        Measure.restrict_univ, zero_add] using h
    · have h := (hweave MeasurableSet.empty f).2
      simpa only [Measure.restrict_empty, integral_zero_measure, compl_empty,
        Measure.restrict_univ, zero_add] using h
  exact ⟨hχ.isContinuousLGFrame, hξ.isContinuousLGFrame, ha, hab, hweave⟩

/-- Diagonal reduction: a pair `(χ, χ)` is `(a, b)`-woven continuous `L`-$g$-frames if and only if
`χ` is a continuous `(a, b)`-`L`-$g$-frame. -/
theorem isWovenContinuousLGFrameWithBounds_self_iff {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} {a b : ℝ} :
    IsWovenContinuousLGFrameWithBounds μ L χ χ a b ↔
      IsContinuousLGFrameWithBounds μ L χ a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hχ_lg, _, ha, hab, hweave⟩ := h
    obtain ⟨_, _, hχ0⟩ := hχ_lg
    refine ⟨ha, hab, fun f ↦ ⟨hχ0.integrable f, ?_, ?_⟩⟩
    · simpa only [Measure.restrict_univ, compl_univ, Measure.restrict_empty, integral_zero_measure,
        add_zero] using (hweave MeasurableSet.univ f).1
    · simpa only [Measure.restrict_univ, compl_univ, Measure.restrict_empty, integral_zero_measure,
        add_zero] using (hweave MeasurableSet.univ f).2
  · refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds h.integrable h.integrable
      h.lower_pos h.le fun J hJ f ↦ ?_
    rw [integral_add_compl hJ (h.integrable f)]
    exact ⟨h.lower_le f, h.le_upper f⟩

section SynthesisAtomicDefs

variable [∀ ς, CompleteSpace (K ς)] {e : ℕ → ∀ ς : A, K ς}

/-- **Definition 2.1**: An operator family `χ : ∀ ς : A, H →L[𝕜] K ς` is an **atomic $g$-family
for `L`** (with respect to `(he, μ)`) if `χ` is `(e, μ)`-weakly measurable and continuous $g$-Bessel
and there exists `α > 0` such that every `f : H` admits `w : FiberDirectIntegralL2 he μ` satisfying
`L f = contGSynthesisCLM he μ χ w` and `‖w‖ ≤ α * ‖f‖`. -/
def IsAtomicGFamily (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (L : H →L[𝕜] H)
    (χ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
    ∃ α > 0, ∀ f : H, ∃ w : FiberDirectIntegralL2 he μ,
      L f = contGSynthesisCLM he μ χ w ∧ ‖w‖ ≤ α * ‖f‖

/-- Definitional equation for `Papers.arxiv_2401_00969.IsAtomicGFamily`. -/
theorem isAtomicGFamily_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (L : H →L[𝕜] H)
    (χ : ∀ ς : A, H →L[𝕜] K ς) :
    IsAtomicGFamily he μ L χ =
      (IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        ∃ α > 0, ∀ f : H, ∃ w : FiberDirectIntegralL2 he μ,
          L f = contGSynthesisCLM he μ χ w ∧ ‖w‖ ≤ α * ‖f‖) := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsAtomicGFamily`. -/
@[simp, grind =]
theorem isAtomicGFamily_iff {he : IsMeasurableFiberSeq 𝕜 e} {μ : Measure A} {L : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς} :
    IsAtomicGFamily he μ L χ ↔
      IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        ∃ α > 0, ∀ f : H, ∃ w : FiberDirectIntegralL2 he μ,
          L f = contGSynthesisCLM he μ χ w ∧ ‖w‖ ≤ α * ‖f‖ := Iff.rfl

/-- **Definition 2.4**: Operator families `χ, ξ : ∀ ς : A, H →L[𝕜] K ς` form a **continuous woven
atomic $g$-family for `L`** (with respect to `(he, μ)`) if both `χ` and `ξ` are `(e, μ)`-weakly
measurable continuous $g$-Bessel families and there exist `α₁ ≥ 0, α₂ ≥ 0` such that for every
`f : H` and every measurable subset `J ⊆ A`, there exist `w, w' : FiberDirectIntegralL2 he μ` with
`‖w‖ ≤ α₁ * ‖f‖`, `‖w'‖ ≤ α₂ * ‖f‖`, and
`L f = T_χ (restrictCLM J w) + T_ξ (restrictCLM Jᶜ w')`. -/
def IsWovenAtomicGFamily (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
    IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
    ∃ α₁ ≥ 0, ∃ α₂ ≥ 0, ∀ (f : H) ⦃J : Set A⦄ (hJ : MeasurableSet J),
      ∃ w w' : FiberDirectIntegralL2 he μ,
        L f = contGSynthesisCLM he μ χ (FiberDirectIntegralL2.restrictCLM he μ hJ w) +
          contGSynthesisCLM he μ ξ (FiberDirectIntegralL2.restrictCLM he μ hJ.compl w') ∧
          ‖w‖ ≤ α₁ * ‖f‖ ∧ ‖w'‖ ≤ α₂ * ‖f‖

/-- Definitional equation for `Papers.arxiv_2401_00969.IsWovenAtomicGFamily`. -/
theorem isWovenAtomicGFamily_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) :
    IsWovenAtomicGFamily he μ L χ ξ =
      (IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
        ∃ α₁ ≥ 0, ∃ α₂ ≥ 0, ∀ (f : H) ⦃J : Set A⦄ (hJ : MeasurableSet J),
          ∃ w w' : FiberDirectIntegralL2 he μ,
            L f = contGSynthesisCLM he μ χ (FiberDirectIntegralL2.restrictCLM he μ hJ w) +
              contGSynthesisCLM he μ ξ (FiberDirectIntegralL2.restrictCLM he μ hJ.compl w') ∧
              ‖w‖ ≤ α₁ * ‖f‖ ∧ ‖w'‖ ≤ α₂ * ‖f‖) := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsWovenAtomicGFamily`. -/
@[simp, grind =]
theorem isWovenAtomicGFamily_iff {he : IsMeasurableFiberSeq 𝕜 e} {μ : Measure A} {L : H →L[𝕜] H}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} :
    IsWovenAtomicGFamily he μ L χ ξ ↔
      IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
        ∃ α₁ ≥ 0, ∃ α₂ ≥ 0, ∀ (f : H) ⦃J : Set A⦄ (hJ : MeasurableSet J),
          ∃ w w' : FiberDirectIntegralL2 he μ,
            L f = contGSynthesisCLM he μ χ (FiberDirectIntegralL2.restrictCLM he μ hJ w) +
              contGSynthesisCLM he μ ξ (FiberDirectIntegralL2.restrictCLM he μ hJ.compl w') ∧
              ‖w‖ ≤ α₁ * ‖f‖ ∧ ‖w'‖ ≤ α₂ * ‖f‖ := Iff.rfl

end SynthesisAtomicDefs

end CompleteDefs

end Definitions

/-! ### Theorem 2.5, Lemma 2.6, Proposition 2.7, and Theorem 2.8 -/

section MainResults

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)] [∀ ς, CompleteSpace (K ς)]
  {e : ℕ → ∀ ς : A, K ς}

/-- **Theorem 2.5**: Every continuous woven atomic $g$-family `(χ, ξ)` for `L` is a pair of woven
continuous `L`-$g$-frames. -/
theorem isWovenContinuousLGFrame_of_isWovenAtomicGFamily (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς}
    (hatom : IsWovenAtomicGFamily he μ L χ ξ) :
    IsWovenContinuousLGFrame μ L χ ξ := by
  obtain ⟨hχ_m, ⟨B₁, hB₁⟩, hξ_m, ⟨B₂, hB₂⟩, α₁, hα₁, α₂, hα₂, hdec⟩ := hatom
  let c : ℝ := α₁ + α₂ + 1
  have hc_pos : 0 < c := by positivity
  let b : ℝ := max (B₁ + B₂) (c⁻¹ ^ 2)
  have ha_pos : 0 < c⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hc_pos)
  have hab : c⁻¹ ^ 2 ≤ b := le_max_right _ _
  refine ⟨c⁻¹ ^ 2, b, IsWovenContinuousLGFrameWithBounds.of_universal_bounds
    hB₁.integrable hB₂.integrable ha_pos hab fun J hJ f ↦ ⟨?_, ?_⟩⟩
  · set g : H := L.adjoint f
    by_cases hg : g = 0
    · rw [hg, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨w, w', hLg, hw, hw'⟩ := hdec g hJ
    have hnorm_g_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hg_sq : ‖g‖ ^ 2 = ‖⟪f, L g⟫_𝕜‖ := by
      have hid : ⟪f, L g⟫_𝕜 = ⟪g, g⟫_𝕜 := (L.adjoint_inner_left g f).symm
      rw [hid, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg g)]
    have hterm1 :
        ‖⟪f, contGSynthesisCLM he μ χ (FiberDirectIntegralL2.restrictCLM he μ hJ w)⟫_𝕜‖ ≤
          Real.sqrt (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) * (α₁ * ‖g‖) := by
      rw [inner_contGSynthesisCLM_right, ← ContinuousLinearMap.adjoint_inner_left,
        FiberDirectIntegralL2.adjoint_restrictCLM he μ hJ]
      have hcs := norm_inner_le_norm (𝕜 := 𝕜)
        (FiberDirectIntegralL2.restrictCLM he μ hJ (contGAnalysisCLM he μ χ f)) w
      have hnorm_r : ‖FiberDirectIntegralL2.restrictCLM he μ hJ (contGAnalysisCLM he μ χ f)‖ =
          Real.sqrt (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) := by
        rw [← Real.sqrt_sq (norm_nonneg _),
          contGAnalysisCLM_apply he hχ_m hB₁.isContinuousGBessel f,
          FiberDirectIntegralL2.norm_restrictCLM_mk_sq he μ hJ]
      rw [hnorm_r] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _))
    have hterm2 :
        ‖⟪f, contGSynthesisCLM he μ ξ (FiberDirectIntegralL2.restrictCLM he μ hJ.compl w')⟫_𝕜‖ ≤
          Real.sqrt (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) * (α₂ * ‖g‖) := by
      rw [inner_contGSynthesisCLM_right, ← ContinuousLinearMap.adjoint_inner_left,
        FiberDirectIntegralL2.adjoint_restrictCLM he μ hJ.compl]
      have hcs := norm_inner_le_norm (𝕜 := 𝕜)
        (FiberDirectIntegralL2.restrictCLM he μ hJ.compl (contGAnalysisCLM he μ ξ f)) w'
      have hnorm_r : ‖FiberDirectIntegralL2.restrictCLM he μ hJ.compl
          (contGAnalysisCLM he μ ξ f)‖ = Real.sqrt (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) := by
        rw [← Real.sqrt_sq (norm_nonneg _),
          contGAnalysisCLM_apply he hξ_m hB₂.isContinuousGBessel f,
          FiberDirectIntegralL2.norm_restrictCLM_mk_sq he μ hJ.compl]
      rw [hnorm_r] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hw' (Real.sqrt_nonneg _))
    set E_sum : ℝ := (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ)
    have hJ_nn : 0 ≤ ∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hJc_nn : 0 ≤ ∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hs1 : Real.sqrt (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ Real.sqrt E_sum :=
      Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ Real.sqrt E_sum :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq_le : ‖g‖ * ‖g‖ ≤ (c * Real.sqrt E_sum) * ‖g‖ := by
      calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
        _ = ‖⟪f, L g⟫_𝕜‖ := hg_sq
        _ = ‖⟪f, contGSynthesisCLM he μ χ (FiberDirectIntegralL2.restrictCLM he μ hJ w)⟫_𝕜 +
              ⟪f, contGSynthesisCLM he μ ξ
                (FiberDirectIntegralL2.restrictCLM he μ hJ.compl w')⟫_𝕜‖ := by
            rw [hLg, inner_add_right]
        _ ≤ ‖⟪f, contGSynthesisCLM he μ χ (FiberDirectIntegralL2.restrictCLM he μ hJ w)⟫_𝕜‖ +
              ‖⟪f, contGSynthesisCLM he μ ξ
                (FiberDirectIntegralL2.restrictCLM he μ hJ.compl w')⟫_𝕜‖ := norm_add_le _ _
        _ ≤ Real.sqrt (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) * (α₁ * ‖g‖) +
              Real.sqrt (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) * (α₂ * ‖g‖) := add_le_add hterm1 hterm2
        _ ≤ Real.sqrt E_sum * (α₁ * ‖g‖) + Real.sqrt E_sum * (α₂ * ‖g‖) :=
            add_le_add (mul_le_mul_of_nonneg_right hs1 (by positivity))
              (mul_le_mul_of_nonneg_right hs2 (by positivity))
        _ = ((α₁ + α₂) * Real.sqrt E_sum) * ‖g‖ := by ring
        _ ≤ (c * Real.sqrt E_sum) * ‖g‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hnorm_g_pos.le
            dsimp only [c]; linarith
    have hg_le : ‖g‖ ≤ c * Real.sqrt E_sum := le_of_mul_le_mul_right hsq_le hnorm_g_pos
    have hg_sq_le : ‖g‖ ^ 2 ≤ c ^ 2 * E_sum := by
      calc ‖g‖ ^ 2 ≤ (c * Real.sqrt E_sum) ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_le 2
        _ = c ^ 2 * E_sum := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc c⁻¹ ^ 2 * ‖g‖ ^ 2 ≤ c⁻¹ ^ 2 * (c ^ 2 * E_sum) :=
          mul_le_mul_of_nonneg_left hg_sq_le ha_pos.le
      _ = (c⁻¹ * c) ^ 2 * E_sum := by ring
      _ = E_sum := by rw [inv_mul_cancel₀ hc_pos.ne', one_pow, one_mul]
  · have hJ_le : (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ B₁ * ‖f‖ ^ 2 := (hB₁.restrict J).integral_le f
    have hJc_le : (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ B₂ * ‖f‖ ^ 2 :=
      (hB₂.restrict Jᶜ).integral_le f
    calc (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ)
        ≤ (B₁ + B₂) * ‖f‖ ^ 2 := by linarith
      _ ≤ b * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- Single-family specialization connecting **Definition 2.1** and **Theorem 2.5**: every atomic
$g$-family `χ` for `L` is a continuous `L`-$g$-frame. -/
theorem isContinuousLGFrame_of_isAtomicGFamily (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς}
    (hatom : IsAtomicGFamily he μ L χ) :
    IsContinuousLGFrame μ L χ := by
  obtain ⟨hχ_m, hχ_b, α, hα, hdec⟩ := hatom
  have hwoven : IsWovenAtomicGFamily he μ L χ χ := by
    refine ⟨hχ_m, hχ_b, hχ_m, hχ_b, α, hα.le, α, hα.le, fun f J hJ ↦ ?_⟩
    obtain ⟨w, hLf, hw⟩ := hdec f
    refine ⟨w, w, ?_, hw, hw⟩
    rw [hLf, ← map_add]
    congr 1
    obtain ⟨s, hs⟩ := Quotient.exists_rep w
    have hmk : FiberDirectIntegralL2.mk he μ s.1 s.2 = w := hs
    rw [← hmk, FiberDirectIntegralL2.restrictCLM_mk, FiberDirectIntegralL2.restrictCLM_mk,
      FiberDirectIntegralL2.mk_add he, FiberDirectIntegralL2.mk_eq_mk_iff]
    refine Eventually.of_forall fun ς ↦ ?_
    by_cases hς : ς ∈ J <;> simp [hς]
  obtain ⟨a, b, hab⟩ := isWovenContinuousLGFrame_of_isWovenAtomicGFamily he hwoven
  exact hab.1

/-- **Lemma 2.6** (repaired one-sided statement): If `χ` and `ξ` are `(e, μ)`-weakly measurable
continuous $g$-Bessel families and `γ * ‖L.adjoint f‖ ≤ ‖contGMixedFrameCLM he μ ξ χ f‖` for some
`γ > 0` and all `f : H`, then `χ` is a continuous `L`-$g$-frame. (See
`README.md#formalization-notes` for the
missing norm bars on `S_{ξ, χ} f` and a counterexample showing `ξ` need not be a continuous
`L`-$g$-frame.) -/
theorem isContinuousLGFrame_of_opNorm_contGMixedFrameCLM_ge (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς}
    (hχ_m : IsMeasurableGFamily e μ χ) (hχ_b : IsContinuousGBessel μ χ)
    (hξ_b : IsContinuousGBessel μ ξ) {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ f : H, γ * ‖L.adjoint f‖ ≤ ‖contGMixedFrameCLM he μ ξ χ f‖) :
    IsContinuousLGFrame μ L χ := by
  obtain ⟨B_χ, hB_χ⟩ := hχ_b
  obtain ⟨B_ξ0, hB_ξ0⟩ := hξ_b
  let B_ξ : ℝ := max B_ξ0 1
  have hB_ξ_pos : 0 < B_ξ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_ξ : IsContinuousGBesselWithBound μ ξ B_ξ := hB_ξ0.mono (le_max_left _ _)
  let a : ℝ := γ ^ 2 / B_ξ
  have ha_pos : 0 < a := div_pos (sq_pos_of_pos hγ) hB_ξ_pos
  let b : ℝ := max B_χ a
  refine ⟨a, b, ha_pos, le_max_right _ _, fun f ↦ ⟨hB_χ.integrable f, ?_, ?_⟩⟩
  · have hnorm : γ * ‖L.adjoint f‖ ≤ Real.sqrt B_ξ * ‖contGAnalysisCLM he μ χ f‖ := by
      calc γ * ‖L.adjoint f‖ ≤ ‖contGMixedFrameCLM he μ ξ χ f‖ := hbound f
        _ = ‖contGSynthesisCLM he μ ξ (contGAnalysisCLM he μ χ f)‖ := rfl
        _ ≤ ‖contGSynthesisCLM he μ ξ‖ * ‖contGAnalysisCLM he μ χ f‖ :=
            (contGSynthesisCLM he μ ξ).le_opNorm _
        _ ≤ Real.sqrt B_ξ * ‖contGAnalysisCLM he μ χ f‖ :=
            mul_le_mul_of_nonneg_right (hB_ξ.opNorm_contGSynthesisCLM_le he) (norm_nonneg _)
    have hsq : γ ^ 2 * ‖L.adjoint f‖ ^ 2 ≤ B_ξ * ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := by
      calc γ ^ 2 * ‖L.adjoint f‖ ^ 2 = (γ * ‖L.adjoint f‖) ^ 2 := by ring
        _ ≤ (Real.sqrt B_ξ * ‖contGAnalysisCLM he μ χ f‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hnorm 2
        _ = B_ξ * ‖contGAnalysisCLM he μ χ f‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hB_ξ_pos.le]
        _ = B_ξ * ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := by
            rw [norm_contGAnalysisCLM_apply_sq he hχ_m hB_χ.isContinuousGBessel]
    exact (div_mul_eq_mul_div (γ ^ 2) B_ξ (‖L.adjoint f‖ ^ 2)).symm ▸
      (div_le_iff₀' hB_ξ_pos).mpr hsq
  · exact (hB_χ.integral_le f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- **Lemma 2.6** (symmetric two-sided repair): Adding the adjoint bound
`γ' * ‖L.adjoint f‖ ≤ ‖contGMixedFrameCLM he μ χ ξ f‖` ensures that both `χ` and `ξ` are
continuous `L`-$g$-frames. -/
theorem isContinuousLGFrame_pair_of_opNorm_contGMixedFrameCLM_ge (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς}
    (hχ_m : IsMeasurableGFamily e μ χ) (hχ_b : IsContinuousGBessel μ χ)
    (hξ_m : IsMeasurableGFamily e μ ξ) (hξ_b : IsContinuousGBessel μ ξ)
    {γ γ' : ℝ} (hγ : 0 < γ) (hγ' : 0 < γ')
    (hbound₁ : ∀ f : H, γ * ‖L.adjoint f‖ ≤ ‖contGMixedFrameCLM he μ ξ χ f‖)
    (hbound₂ : ∀ f : H, γ' * ‖L.adjoint f‖ ≤ ‖contGMixedFrameCLM he μ χ ξ f‖) :
    IsContinuousLGFrame μ L χ ∧ IsContinuousLGFrame μ L ξ :=
  ⟨isContinuousLGFrame_of_opNorm_contGMixedFrameCLM_ge he hχ_m hχ_b hξ_b hγ hbound₁,
    isContinuousLGFrame_of_opNorm_contGMixedFrameCLM_ge he hξ_m hξ_b hχ_b hγ' hbound₂⟩

/-- **Proposition 2.7** (repaired one-sided statement): Let `χ, ξ, χ', ξ'` be `(e, μ)`-weakly
measurable continuous $g$-Bessel families with bounds `B₁, B₂, B₃, B₄`. If there exists `γ > 0`
such that `γ * ‖L.adjoint f‖ ≤ ‖(S_{χ, χ'}^J + S_{ξ, ξ'}^{Jᶜ}) f‖` for every measurable `J ⊆ A`
and `f : H`, then `(χ', ξ')` are woven continuous `L`-$g$-frames. (See
`README.md#formalization-notes` for why `(χ, ξ)`
need not be woven without the adjoint bound.) -/
theorem isWovenContinuousLGFrame_of_opNorm_mixed_sum_ge (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ χ' ξ' : ∀ ς : A, H →L[𝕜] K ς}
    {B₁ B₂ B₃ B₄ γ : ℝ}
    (hχ : IsContinuousGBesselWithBound μ χ B₁)
    (hξ : IsContinuousGBesselWithBound μ ξ B₂)
    (hχ'_m : IsMeasurableGFamily e μ χ') (hχ' : IsContinuousGBesselWithBound μ χ' B₃)
    (hξ'_m : IsMeasurableGFamily e μ ξ') (hξ' : IsContinuousGBesselWithBound μ ξ' B₄)
    (hγ : 0 < γ)
    (hbound : ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
      γ * ‖L.adjoint f‖ ≤
        ‖(contGMixedFrameOnCLM he μ J χ χ' + contGMixedFrameOnCLM he μ Jᶜ ξ ξ') f‖) :
    IsWovenContinuousLGFrame μ L χ' ξ' := by
  let S : ℝ := Real.sqrt B₁ + Real.sqrt B₂ + 1
  have hS_pos : 0 < S := by positivity
  let a : ℝ := γ ^ 2 / S ^ 2
  have ha_pos : 0 < a := div_pos (sq_pos_of_pos hγ) (sq_pos_of_pos hS_pos)
  let b : ℝ := max (B₃ + B₄) a
  refine ⟨a, b, IsWovenContinuousLGFrameWithBounds.of_universal_bounds
    hχ'.integrable hξ'.integrable ha_pos (le_max_right _ _) fun J hJ f ↦ ⟨?_, ?_⟩⟩
  · set E_sum : ℝ := (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ)
    have hJ_nn : 0 ≤ ∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hJc_nn : 0 ≤ ∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hs1 : Real.sqrt (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) ≤ Real.sqrt E_sum :=
      Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ) ≤ Real.sqrt E_sum :=
      Real.sqrt_le_sqrt (by linarith)
    have h1 := norm_contGMixedFrameOnCLM_apply_le he J hχ hχ'_m hχ'.isContinuousGBessel f
    have h2 := norm_contGMixedFrameOnCLM_apply_le he Jᶜ hξ hξ'_m hξ'.isContinuousGBessel f
    have hlin : γ * ‖L.adjoint f‖ ≤ S * Real.sqrt E_sum := by
      calc γ * ‖L.adjoint f‖
          ≤ ‖(contGMixedFrameOnCLM he μ J χ χ' + contGMixedFrameOnCLM he μ Jᶜ ξ ξ') f‖ :=
              hbound hJ f
        _ ≤ ‖contGMixedFrameOnCLM he μ J χ χ' f‖ +
              ‖contGMixedFrameOnCLM he μ Jᶜ ξ ξ' f‖ := norm_add_le _ _
        _ ≤ Real.sqrt B₁ * Real.sqrt (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) +
              Real.sqrt B₂ * Real.sqrt (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ) := add_le_add h1 h2
        _ ≤ Real.sqrt B₁ * Real.sqrt E_sum + Real.sqrt B₂ * Real.sqrt E_sum :=
            add_le_add (mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg _))
        _ ≤ S * Real.sqrt E_sum := by
            have hle : Real.sqrt B₁ + Real.sqrt B₂ ≤ S := by dsimp only [S]; linarith
            calc Real.sqrt B₁ * Real.sqrt E_sum + Real.sqrt B₂ * Real.sqrt E_sum
                = (Real.sqrt B₁ + Real.sqrt B₂) * Real.sqrt E_sum := by ring
              _ ≤ S * Real.sqrt E_sum := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    have hsq : γ ^ 2 * ‖L.adjoint f‖ ^ 2 ≤ S ^ 2 * E_sum := by
      calc γ ^ 2 * ‖L.adjoint f‖ ^ 2 = (γ * ‖L.adjoint f‖) ^ 2 := by ring
        _ ≤ (S * Real.sqrt E_sum) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
        _ = S ^ 2 * E_sum := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (div_mul_eq_mul_div (γ ^ 2) (S ^ 2) (‖L.adjoint f‖ ^ 2)).symm ▸
      (div_le_iff₀' (sq_pos_of_pos hS_pos)).mpr hsq
  · have h3 : (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) ≤ B₃ * ‖f‖ ^ 2 := (hχ'.restrict J).integral_le f
    have h4 : (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ) ≤ B₄ * ‖f‖ ^ 2 := (hξ'.restrict Jᶜ).integral_le f
    calc (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ)
        ≤ (B₃ + B₄) * ‖f‖ ^ 2 := by linarith
      _ ≤ b * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- **Proposition 2.7** (symmetric two-sided repair): Adding the adjoint bound
`γ' * ‖L.adjoint f‖ ≤ ‖(S_{χ', χ}^J + S_{ξ', ξ}^{Jᶜ}) f‖` guarantees that both `(χ', ξ')` and
`(χ, ξ)` are woven continuous `L`-$g$-frames. -/
theorem isWovenContinuousLGFrame_both_of_opNorm_mixed_sum_ge (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ χ' ξ' : ∀ ς : A, H →L[𝕜] K ς}
    {B₁ B₂ B₃ B₄ γ γ' : ℝ}
    (hχ_m : IsMeasurableGFamily e μ χ) (hχ : IsContinuousGBesselWithBound μ χ B₁)
    (hξ_m : IsMeasurableGFamily e μ ξ) (hξ : IsContinuousGBesselWithBound μ ξ B₂)
    (hχ'_m : IsMeasurableGFamily e μ χ') (hχ' : IsContinuousGBesselWithBound μ χ' B₃)
    (hξ'_m : IsMeasurableGFamily e μ ξ') (hξ' : IsContinuousGBesselWithBound μ ξ' B₄)
    (hγ : 0 < γ) (hγ' : 0 < γ')
    (hbound₁ : ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
      γ * ‖L.adjoint f‖ ≤
        ‖(contGMixedFrameOnCLM he μ J χ χ' + contGMixedFrameOnCLM he μ Jᶜ ξ ξ') f‖)
    (hbound₂ : ∀ ⦃J : Set A⦄, MeasurableSet J → ∀ f : H,
      γ' * ‖L.adjoint f‖ ≤
        ‖(contGMixedFrameOnCLM he μ J χ' χ + contGMixedFrameOnCLM he μ Jᶜ ξ' ξ) f‖) :
    IsWovenContinuousLGFrame μ L χ' ξ' ∧ IsWovenContinuousLGFrame μ L χ ξ :=
  ⟨isWovenContinuousLGFrame_of_opNorm_mixed_sum_ge he hχ hξ hχ'_m hχ' hξ'_m hξ' hγ hbound₁,
    isWovenContinuousLGFrame_of_opNorm_mixed_sum_ge he hχ' hξ' hχ_m hχ hξ_m hξ hγ' hbound₂⟩

/-! ### Theorem 2.8(1)–(2): Direct-sum and pointwise-sum permanence -/

section DirectSumWeaving

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
  {K' : A → Type*} [∀ ς, NormedAddCommGroup (K' ς)] [∀ ς, InnerProductSpace 𝕜 (K' ς)]

/-- Fiberwise `L²` direct sum `χ ς ⊕ χ' ς : WithLp 2 (H × H') →L[𝕜] WithLp 2 (K ς × K' ς)` of two
continuous operator families, constructed via `ContinuousLinearMap.blockOp`. -/
noncomputable def directSumContinuousGFamily (χ : ∀ ς : A, H →L[𝕜] K ς)
    (χ' : ∀ ς : A, H' →L[𝕜] K' ς) (ς : A) :
    WithLp 2 (H × H') →L[𝕜] WithLp 2 (K ς × K' ς) :=
  ContinuousLinearMap.blockOp (χ ς) 0 0 (χ' ς)

omit [CompleteSpace H] [MeasurableSpace A] [∀ ς, CompleteSpace (K ς)] [CompleteSpace H'] in
/-- Pointwise evaluation of `directSumContinuousGFamily`. -/
@[simp, grind =]
theorem directSumContinuousGFamily_apply (χ : ∀ ς : A, H →L[𝕜] K ς)
    (χ' : ∀ ς : A, H' →L[𝕜] K' ς) (ς : A) (fg : WithLp 2 (H × H')) :
    directSumContinuousGFamily χ χ' ς fg = WithLp.toLp 2 (χ ς fg.fst, χ' ς fg.snd) := by
  simp [directSumContinuousGFamily]

omit [∀ ς, CompleteSpace (K ς)] in
/-- **Theorem 2.8(1)**: If `(χ, ξ)` are `(a, b)`-woven continuous `L`-$g$-frames on `H` and
`(χ', ξ')` are `(a', b')`-woven continuous `L'`-$g$-frames on `H'`, then
`(χ ⊕ χ', ξ ⊕ ξ')` are `(min a a', max b b')`-woven continuous `(L ⊕ L')`-$g$-frames on
`WithLp 2 (H × H')`. -/
theorem isWovenContinuousLGFrameWithBounds_directSum {μ : Measure A}
    {L : H →L[𝕜] H} {L' : H' →L[𝕜] H'}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} {χ' ξ' : ∀ ς : A, H' →L[𝕜] K' ς}
    {a b a' b' : ℝ}
    (h1 : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (h2 : IsWovenContinuousLGFrameWithBounds μ L' χ' ξ' a' b') :
    IsWovenContinuousLGFrameWithBounds μ (ContinuousLinearMap.blockOp L 0 0 L')
      (directSumContinuousGFamily χ χ') (directSumContinuousGFamily ξ ξ')
      (min a a') (max b b') := by
  obtain ⟨hχ_lg, hξ_lg, ha, hab, hweave1⟩ := h1
  obtain ⟨hχ'_lg, hξ'_lg, ha', ha'b', hweave2⟩ := h2
  have hχ_int : ∀ fg : WithLp 2 (H × H'),
      Integrable (fun ς ↦ ‖directSumContinuousGFamily χ χ' ς fg‖ ^ 2) μ := fun fg ↦ by
    have hpt : (fun ς : A ↦ ‖directSumContinuousGFamily χ χ' ς fg‖ ^ 2) =
        fun ς ↦ ‖χ ς fg.fst‖ ^ 2 + ‖χ' ς fg.snd‖ ^ 2 := by
      ext ς
      rw [directSumContinuousGFamily_apply, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [hpt]
    exact (hχ_lg.isContinuousGBessel.integrable fg.fst).add
      (hχ'_lg.isContinuousGBessel.integrable fg.snd)
  have hξ_int : ∀ fg : WithLp 2 (H × H'),
      Integrable (fun ς ↦ ‖directSumContinuousGFamily ξ ξ' ς fg‖ ^ 2) μ := fun fg ↦ by
    have hpt : (fun ς : A ↦ ‖directSumContinuousGFamily ξ ξ' ς fg‖ ^ 2) =
        fun ς ↦ ‖ξ ς fg.fst‖ ^ 2 + ‖ξ' ς fg.snd‖ ^ 2 := by
      ext ς
      rw [directSumContinuousGFamily_apply, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [hpt]
    exact (hξ_lg.isContinuousGBessel.integrable fg.fst).add
      (hξ'_lg.isContinuousGBessel.integrable fg.snd)
  have hmin_pos : 0 < min a a' := lt_min ha ha'
  have hminmax : min a a' ≤ max b b' := (min_le_left a a').trans (hab.trans (le_max_left b b'))
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds hχ_int hξ_int hmin_pos hminmax
    fun J hJ fg ↦ ?_
  have hadj_sq : ‖(ContinuousLinearMap.blockOp L 0 0 L').adjoint fg‖ ^ 2 =
      ‖L.adjoint fg.fst‖ ^ 2 + ‖L'.adjoint fg.snd‖ ^ 2 := by
    simp only [ContinuousLinearMap.adjoint_blockOp, map_zero,
      ContinuousLinearMap.blockOp_apply, zero_apply, add_zero, zero_add,
      WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hfg_sq : ‖fg‖ ^ 2 = ‖fg.fst‖ ^ 2 + ‖fg.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 fg
  have hint_J : (∫ ς in J, ‖directSumContinuousGFamily χ χ' ς fg‖ ^ 2 ∂μ) =
      (∫ ς in J, ‖χ ς fg.fst‖ ^ 2 ∂μ) + (∫ ς in J, ‖χ' ς fg.snd‖ ^ 2 ∂μ) := by
    have hpt : (fun ς : A ↦ ‖directSumContinuousGFamily χ χ' ς fg‖ ^ 2) =
        fun ς ↦ ‖χ ς fg.fst‖ ^ 2 + ‖χ' ς fg.snd‖ ^ 2 := by
      ext ς
      rw [directSumContinuousGFamily_apply, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [hpt, integral_add (hχ_lg.isContinuousGBessel.integrable fg.fst).integrableOn
      (hχ'_lg.isContinuousGBessel.integrable fg.snd).integrableOn]
  have hint_Jc : (∫ ς in Jᶜ, ‖directSumContinuousGFamily ξ ξ' ς fg‖ ^ 2 ∂μ) =
      (∫ ς in Jᶜ, ‖ξ ς fg.fst‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ' ς fg.snd‖ ^ 2 ∂μ) := by
    have hpt : (fun ς : A ↦ ‖directSumContinuousGFamily ξ ξ' ς fg‖ ^ 2) =
        fun ς ↦ ‖ξ ς fg.fst‖ ^ 2 + ‖ξ' ς fg.snd‖ ^ 2 := by
      ext ς
      rw [directSumContinuousGFamily_apply, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [hpt, integral_add (hξ_lg.isContinuousGBessel.integrable fg.fst).integrableOn
      (hξ'_lg.isContinuousGBessel.integrable fg.snd).integrableOn]
  obtain ⟨hlo1, hhi1⟩ := hweave1 hJ fg.fst
  obtain ⟨hlo2, hhi2⟩ := hweave2 hJ fg.snd
  rw [hint_J, hint_Jc]
  refine ⟨?_, ?_⟩
  · rw [hadj_sq, mul_add]
    have hm1 : min a a' * ‖L.adjoint fg.fst‖ ^ 2 ≤ a * ‖L.adjoint fg.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left a a') (sq_nonneg _)
    have hm2 : min a a' * ‖L'.adjoint fg.snd‖ ^ 2 ≤ a' * ‖L'.adjoint fg.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right a a') (sq_nonneg _)
    linarith
  · rw [hfg_sq, mul_add]
    have hm1 : b * ‖fg.fst‖ ^ 2 ≤ max b b' * ‖fg.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left b b') (sq_nonneg _)
    have hm2 : b' * ‖fg.snd‖ ^ 2 ≤ max b b' * ‖fg.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right b b') (sq_nonneg _)
    linarith

end DirectSumWeaving

private lemma integral_norm_add_sq_eq_sum (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A}
    (J : Set A) {Φ Ψ : ∀ ς : A, H →L[𝕜] K ς} (hΦ_m : IsMeasurableGFamily e μ Φ)
    (hΦ_b : IsContinuousGBessel μ Φ) (hΨ_m : IsMeasurableGFamily e μ Ψ)
    (hΨ_b : IsContinuousGBessel μ Ψ) (f : H) :
    (∫ ς in J, ‖(Φ ς + Ψ ς) f‖ ^ 2 ∂μ) =
      (∫ ς in J, ‖Φ ς f‖ ^ 2 ∂μ) + (∫ ς in J, ‖Ψ ς f‖ ^ 2 ∂μ) +
        RCLike.re ⟪contGMixedFrameOnCLM he μ J Ψ Φ f, f⟫_𝕜 +
        RCLike.re ⟪contGMixedFrameOnCLM he μ J Φ Ψ f, f⟫_𝕜 := by
  have h1_int := (hΦ_b.integrable f).integrableOn (s := J)
  have h2_int := (hΨ_b.integrable f).integrableOn (s := J)
  have hc1_int := he.integrable_inner
    ((hΦ_m.isSquareIntegrableFiberSection_apply hΦ_b f).restrict J)
    ((hΨ_m.isSquareIntegrableFiberSection_apply hΨ_b f).restrict J)
  have hc2_int := he.integrable_inner
    ((hΨ_m.isSquareIntegrableFiberSection_apply hΨ_b f).restrict J)
    ((hΦ_m.isSquareIntegrableFiberSection_apply hΦ_b f).restrict J)
  rw [inner_contGMixedFrameOnCLM he J hΨ_m hΨ_b hΦ_m hΦ_b f f,
    inner_contGMixedFrameOnCLM he J hΦ_m hΦ_b hΨ_m hΨ_b f f]
  have hre1 : RCLike.re (∫ ς in J, ⟪Φ ς f, Ψ ς f⟫_𝕜 ∂μ) =
      ∫ ς in J, RCLike.re ⟪Φ ς f, Ψ ς f⟫_𝕜 ∂μ := by
    simpa using ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm hc1_int).symm
  have hre2 : RCLike.re (∫ ς in J, ⟪Ψ ς f, Φ ς f⟫_𝕜 ∂μ) =
      ∫ ς in J, RCLike.re ⟪Ψ ς f, Φ ς f⟫_𝕜 ∂μ := by
    simpa using ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm hc2_int).symm
  rw [hre1, hre2]
  have h12 : Integrable (fun ς ↦ ‖Φ ς f‖ ^ 2 + ‖Ψ ς f‖ ^ 2) (μ.restrict J) := h1_int.add h2_int
  have h123 : Integrable (fun ς ↦ (‖Φ ς f‖ ^ 2 + ‖Ψ ς f‖ ^ 2) + RCLike.re ⟪Φ ς f, Ψ ς f⟫_𝕜)
      (μ.restrict J) := h12.add hc1_int.re
  rw [← integral_add h1_int h2_int, ← integral_add h12 hc1_int.re,
    ← integral_add h123 hc2_int.re]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  dsimp only
  rw [add_apply]
  have hexp := @norm_add_sq 𝕜 (K ς) _ _ _ (Φ ς f) (Ψ ς f)
  have hsym : RCLike.re ⟪Ψ ς f, Φ ς f⟫_𝕜 = RCLike.re ⟪Φ ς f, Ψ ς f⟫_𝕜 := by
    rw [← inner_conj_symm (Ψ ς f) (Φ ς f), RCLike.conj_re]
  linarith

/-- **Theorem 2.8(2)**: If `(χ, ξ)` are `(a, b)`-woven and `(χ', ξ')` are `(a', b')`-woven
continuous `L`-$g$-frames on `(H, K)` that are `(e, μ)`-weakly measurable, and for every measurable
`J ⊆ A` the self-adjoint cross-sum
`S_{χ', χ}^J + S_{χ, χ'}^J + S_{ξ', ξ}^{Jᶜ} + S_{ξ, ξ'}^{Jᶜ}` is positive in the Loewner order,
then `(χ + χ', ξ + ξ')` are woven continuous `L`-$g$-frames (with universal bounds `a + a'` and
`2 * (b + b')`). -/
theorem isWovenContinuousLGFrame_add_of_mixed_positive (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ χ' ξ' : ∀ ς : A, H →L[𝕜] K ς}
    {a b a' b' : ℝ}
    (hχ_m : IsMeasurableGFamily e μ χ) (hξ_m : IsMeasurableGFamily e μ ξ)
    (hχ'_m : IsMeasurableGFamily e μ χ') (hξ'_m : IsMeasurableGFamily e μ ξ')
    (h1 : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (h2 : IsWovenContinuousLGFrameWithBounds μ L χ' ξ' a' b')
    (hpos : ∀ ⦃J : Set A⦄, MeasurableSet J →
      (0 : H →L[𝕜] H) ≤
        contGMixedFrameOnCLM he μ J χ' χ + contGMixedFrameOnCLM he μ J χ χ' +
          contGMixedFrameOnCLM he μ Jᶜ ξ' ξ + contGMixedFrameOnCLM he μ Jᶜ ξ ξ') :
    IsWovenContinuousLGFrameWithBounds μ L (fun ς ↦ χ ς + χ' ς) (fun ς ↦ ξ ς + ξ' ς)
      (a + a') (2 * (b + b')) := by
  obtain ⟨hχ_lg, hξ_lg, ha, hab, hweave1⟩ := h1
  obtain ⟨hχ'_lg, hξ'_lg, ha', ha'b', hweave2⟩ := h2
  have hχ_b := hχ_lg.isContinuousGBessel
  have hξ_b := hξ_lg.isContinuousGBessel
  have hχ'_b := hχ'_lg.isContinuousGBessel
  have hξ'_b := hξ'_lg.isContinuousGBessel
  have hadd_χ_int : ∀ f : H, Integrable (fun ς ↦ ‖(χ ς + χ' ς) f‖ ^ 2) μ := fun f ↦ by
    have hs1 : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ χ ς f) :=
      hχ_m.isSquareIntegrableFiberSection_apply hχ_b f
    have hs2 : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ χ' ς f) :=
      hχ'_m.isSquareIntegrableFiberSection_apply hχ'_b f
    exact (hs1.add he hs2).2
  have hadd_ξ_int : ∀ f : H, Integrable (fun ς ↦ ‖(ξ ς + ξ' ς) f‖ ^ 2) μ := fun f ↦ by
    have hs1 : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ ξ ς f) :=
      hξ_m.isSquareIntegrableFiberSection_apply hξ_b f
    have hs2 : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ ξ' ς f) :=
      hξ'_m.isSquareIntegrableFiberSection_apply hξ'_b f
    exact (hs1.add he hs2).2
  have haa'_pos : 0 < a + a' := add_pos ha ha'
  have hab_le : a + a' ≤ 2 * (b + b') := by linarith
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds hadd_χ_int hadd_ξ_int
    haa'_pos hab_le fun J hJ f ↦ ⟨?_, ?_⟩
  · have hcross_nonneg : 0 ≤ RCLike.re
        ⟪(contGMixedFrameOnCLM he μ J χ' χ + contGMixedFrameOnCLM he μ J χ χ' +
          contGMixedFrameOnCLM he μ Jᶜ ξ' ξ + contGMixedFrameOnCLM he μ Jᶜ ξ ξ') f, f⟫_𝕜 := by
      have hp := hpos hJ
      rw [ContinuousLinearMap.le_def, sub_zero] at hp
      exact hp.re_inner_nonneg_left f
    have hre_J := integral_norm_add_sq_eq_sum he J hχ_m hχ_b hχ'_m hχ'_b f
    have hre_Jc := integral_norm_add_sq_eq_sum he Jᶜ hξ_m hξ_b hξ'_m hξ'_b f
    simp only [add_apply, inner_add_left, map_add] at hcross_nonneg
    have hlo1 := (hweave1 hJ f).1
    have hlo2 := (hweave2 hJ f).1
    rw [hre_J, hre_Jc, add_mul]
    linarith
  · have hJ_le : (∫ ς in J, ‖(χ ς + χ' ς) f‖ ^ 2 ∂μ) ≤
        2 * ((∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ)) := by
      rw [← integral_add (hχ_b.integrable f).integrableOn (hχ'_b.integrable f).integrableOn,
        ← integral_const_mul]
      refine integral_mono_ae (hadd_χ_int f).integrableOn
        (((hχ_b.integrable f).integrableOn.add
          (hχ'_b.integrable f).integrableOn).const_mul 2)
        (Eventually.of_forall fun ς ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [add_apply]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (χ ς f) (χ' ς f)) 2
      linarith [sq_nonneg (‖χ ς f‖ - ‖χ' ς f‖)]
    have hJc_le : (∫ ς in Jᶜ, ‖(ξ ς + ξ' ς) f‖ ^ 2 ∂μ) ≤
        2 * ((∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ)) := by
      rw [← integral_add (hξ_b.integrable f).integrableOn (hξ'_b.integrable f).integrableOn,
        ← integral_const_mul]
      refine integral_mono_ae (hadd_ξ_int f).integrableOn
        (((hξ_b.integrable f).integrableOn.add
          (hξ'_b.integrable f).integrableOn).const_mul 2)
        (Eventually.of_forall fun ς ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [add_apply]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (ξ ς f) (ξ' ς f)) 2
      linarith [sq_nonneg (‖ξ ς f‖ - ‖ξ' ς f‖)]
    have hhi1 := (hweave1 hJ f).2
    have hhi2 := (hweave2 hJ f).2
    linarith

end MainResults

end Papers.arxiv_2401_00969
