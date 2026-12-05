module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Some generalized
   inequalities in Riemannian Geometry", arXiv:2411.07260, https://arxiv.org/abs/2411.07260v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

/-!
# Definitions and Faithful Theorem Statements for arXiv:2411.07260

Canonical Riemannian-manifold definitions for the distributional differential inequalities and exact
statement propositions of the eight claimed inequalities in Shouvik Datta Choudhury,
*Some generalized inequalities in Riemannian Geometry* (`arXiv:2411.07260`).

## Main declarations

- `Papers.arxiv_2411_07260.HasDistributionalLaplaceLowerBound`: distributional inequality
  `Δ ρ ≥ C / ρ` against nonnegative compactly supported smooth test functions.
- `Papers.arxiv_2411_07260.HasDistributionalDivPLaplaceLowerBound`: distributional inequality
  `div(a ρ^γ |∇ρ|^{p-2} ∇ρ) ≥ C / ρ^δ` against nonnegative compactly supported smooth test
  functions.
- `Papers.arxiv_2411_07260.HasDistributionalNegDivPLaplaceLowerBound`: distributional inequality
  `-div(a |∇ρ|^{p-2} ∇ρ) ≥ b ρ^{-δ}` against nonnegative compactly supported smooth test
  functions.
- `Papers.arxiv_2411_07260.Theorem1Stmt` .. `Papers.arxiv_2411_07260.Theorem8Stmt`,
  `Papers.arxiv_2411_07260.Theorem7Hypotheses`,
  `Papers.arxiv_2411_07260.Theorem7IncompleteStmt`: faithful formal statements of all eight
  claims on canonical Mathlib/TauCeti Riemannian manifold carriers.

## Source correspondence

- `main.tex` (`arXiv:2411.07260`), Section `Theorems and Proofs`:
  - First theorem (`main.tex:86-94`): `Theorem1Stmt`
  - Second theorem (`main.tex:172-177`): `Theorem2Stmt`
  - Third theorem (`main.tex:186-191`): `Theorem3Stmt`
  - Fourth theorem (`main.tex:195-206`): `Theorem4Stmt`
  - Fifth theorem (`main.tex:306-311`): `Theorem5Stmt`
  - Sixth theorem (`main.tex:315-320`): `Theorem6Stmt`
  - Seventh theorem (`main.tex:324-336`): `Theorem7Hypotheses`, `Theorem7IncompleteStmt`
  - Eighth theorem (`main.tex:390-415`): `Theorem8Stmt`

## Formalization Notes

All eight theorems in `main.tex` are false as stated (and the
hypotheses of the seventh theorem are mutually inconsistent on any nonempty complete Riemannian
manifold); this file records their exact statements without modification for formal refutation.
-/

public section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2411_07260

/-! ### Distributional differential inequality predicates -/

section Distributional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Distributional lower bound `Δ ρ ≥ C / ρ` on a smooth Riemannian manifold `M`, tested against
every nonnegative compactly supported smooth function `ψ` with integrability of both pairings. -/
def HasDistributionalLaplaceLowerBound
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (ρ : M → ℝ) (C : ℝ) : Prop :=
  ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
    Integrable (fun x ↦ ρ x * TauCeti.Manifold.laplaceBeltrami I ψ x)
      (TauCeti.riemannianVolume I M) ∧
    Integrable (fun x ↦ (C / ρ x) * ψ x) (TauCeti.riemannianVolume I M) ∧
    ∫ x, (C / ρ x) * ψ x ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x * TauCeti.Manifold.laplaceBeltrami I ψ x ∂TauCeti.riemannianVolume I M

theorem hasDistributionalLaplaceLowerBound_iff
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (ρ : M → ℝ) (C : ℝ) :
    HasDistributionalLaplaceLowerBound I ρ C ↔
      ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
        Integrable (fun x ↦ ρ x * TauCeti.Manifold.laplaceBeltrami I ψ x)
          (TauCeti.riemannianVolume I M) ∧
        Integrable (fun x ↦ (C / ρ x) * ψ x) (TauCeti.riemannianVolume I M) ∧
        ∫ x, (C / ρ x) * ψ x ∂TauCeti.riemannianVolume I M ≤
          ∫ x, ρ x * TauCeti.Manifold.laplaceBeltrami I ψ x ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Distributional lower bound `div (a ρ ^ γ |∇ρ| ^ (p - 2) ∇ρ) ≥ C / ρ ^ δ` on a Riemannian
manifold `M`, defined via integration by parts against nonnegative compactly supported smooth test
functions `ψ`. -/
def HasDistributionalDivPLaplaceLowerBound (a ρ : M → ℝ) (γ δ C p : ℝ) : Prop :=
  ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
    Integrable
      (fun x ↦ a x * (ρ x) ^ γ * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x))
      (TauCeti.riemannianVolume I M) ∧
    Integrable (fun x ↦ (C / (ρ x) ^ δ) * ψ x) (TauCeti.riemannianVolume I M) ∧
    ∫ x, (C / (ρ x) ^ δ) * ψ x ∂TauCeti.riemannianVolume I M ≤
      -∫ x, a x * (ρ x) ^ γ * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x)
        ∂TauCeti.riemannianVolume I M

theorem hasDistributionalDivPLaplaceLowerBound_iff (a ρ : M → ℝ) (γ δ C p : ℝ) :
    HasDistributionalDivPLaplaceLowerBound I a ρ γ δ C p ↔
      ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
        Integrable
          (fun x ↦ a x * (ρ x) ^ γ * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
            inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x))
          (TauCeti.riemannianVolume I M) ∧
        Integrable (fun x ↦ (C / (ρ x) ^ δ) * ψ x) (TauCeti.riemannianVolume I M) ∧
        ∫ x, (C / (ρ x) ^ δ) * ψ x ∂TauCeti.riemannianVolume I M ≤
          -∫ x, a x * (ρ x) ^ γ * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
            inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x)
            ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Distributional lower bound `-div (a |∇ρ| ^ (p - 2) ∇ρ) ≥ b ρ ^ (-δ)` on a Riemannian
manifold `M`, defined via integration by parts against nonnegative compactly supported smooth test
functions `ψ`. -/
def HasDistributionalNegDivPLaplaceLowerBound (a b ρ : M → ℝ) (δ p : ℝ) : Prop :=
  ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
    Integrable
      (fun x ↦ a x * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x))
      (TauCeti.riemannianVolume I M) ∧
    Integrable (fun x ↦ b x * (ρ x) ^ (-δ) * ψ x) (TauCeti.riemannianVolume I M) ∧
    ∫ x, b x * (ρ x) ^ (-δ) * ψ x ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x)
        ∂TauCeti.riemannianVolume I M

theorem hasDistributionalNegDivPLaplaceLowerBound_iff (a b ρ : M → ℝ) (δ p : ℝ) :
    HasDistributionalNegDivPLaplaceLowerBound I a b ρ δ p ↔
      ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
        Integrable
          (fun x ↦ a x * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
            inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x))
          (TauCeti.riemannianVolume I M) ∧
        Integrable (fun x ↦ b x * (ρ x) ^ (-δ) * ψ x) (TauCeti.riemannianVolume I M) ∧
        ∫ x, b x * (ρ x) ^ (-δ) * ψ x ∂TauCeti.riemannianVolume I M ≤
          ∫ x, a x * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
            inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x)
            ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

end Distributional

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Smooth pointwise divergence lower bound implies the distributional `p`-Laplace divergence
lower bound on any smooth manifold without boundary. -/
theorem hasDistributionalDivPLaplaceLowerBound_of_pointwise
    {a ρ : M → ℝ} {γ δ C p : ℝ}
    (hX : ContMDiff I I.tangent 1
      (T% (fun x : M ↦
        (a x * (ρ x) ^ γ * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2)) •
          TauCeti.Manifold.mgradient I ρ x)))
    (hpt : ∀ x : M,
      C / (ρ x) ^ δ ≤
        TauCeti.Manifold.divergence I
          (fun y : M ↦
            (a y * (ρ y) ^ γ * ‖TauCeti.Manifold.mgradient I ρ y‖ ^ (p - 2)) •
              TauCeti.Manifold.mgradient I ρ y) x)
    (hcont_rhs : Continuous (fun x : M ↦ C / (ρ x) ^ δ)) :
    HasDistributionalDivPLaplaceLowerBound I a ρ γ δ C p := by
  intro ψ hψ hψc hψ0
  let X : (x : M) → TangentSpace I x := fun x ↦
    (a x * (ρ x) ^ γ * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2)) •
      TauCeti.Manifold.mgradient I ρ x
  have hψ1 : ContMDiff I 𝓘(ℝ) 1 ψ := hψ.of_le (by simp)
  have hint_rhs :
      Integrable (fun x ↦ (C / (ρ x) ^ δ) * ψ x) (TauCeti.riemannianVolume I M) :=
    (hcont_rhs.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hint_div :
      Integrable (fun x ↦ ψ x * TauCeti.Manifold.divergence I X x)
        (TauCeti.riemannianVolume I M) :=
    (hψ.continuous.mul
      (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := ∞) (k := 1) (by norm_num)
        (by norm_num) (by simpa using hX)).continuous).integrable_of_hasCompactSupport
      hψc.mul_right
  have hfX : ContMDiff I I.tangent 1 (T% (fun x ↦ ψ x • X x)) :=
    ContMDiff.smul_section hψ1 hX
  have hfXc : HasCompactSupport (β := E) (fun x ↦ ψ x • X x) :=
    hψc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
  have hpt_div (x : M) : TauCeti.Manifold.divergence I (fun y ↦ ψ y • X y) x =
      ψ x * TauCeti.Manifold.divergence I X x + mvfderiv I ψ x (X x) :=
    TauCeti.Manifold.divergence_smul_function I ψ X x ((hψ1 x).mdifferentiableAt one_ne_zero)
      ((hX x).mdifferentiableAt one_ne_zero)
  have hint_mvf : Integrable (fun x ↦ mvfderiv I ψ x (X x)) (TauCeti.riemannianVolume I M) :=
    ((TauCeti.Manifold.integrable_divergence hfX hfXc).sub hint_div).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hpt_div]; ring)
  have hibp := TauCeti.Manifold.integral_mul_divergence (I := I) hψ1 hψc hX
  have hinner_eq : ∀ x, mvfderiv I ψ x (X x) =
      a x * (ρ x) ^ γ * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x) := by
    intro x
    rw [← TauCeti.Manifold.inner_mgradient_right, inner_smul_left, RCLike.conj_to_real]
  refine ⟨hint_mvf.congr (Filter.Eventually.of_forall hinner_eq), hint_rhs, ?_⟩
  have hle : ∫ x, (C / (ρ x) ^ δ) * ψ x ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ψ x * TauCeti.Manifold.divergence I X x ∂TauCeti.riemannianVolume I M := by
    refine integral_mono hint_rhs hint_div fun x ↦ ?_
    rw [mul_comm (ψ x)]
    exact mul_le_mul_of_nonneg_right (hpt x) (hψ0 x)
  rw [hibp, show (fun x ↦ mvfderiv I ψ x (X x)) = _ from funext hinner_eq] at hle
  exact hle

/-- Smooth pointwise negative-divergence lower bound implies the distributional negative-divergence
`p`-Laplace lower bound on any boundaryless smooth manifold. -/
theorem hasDistributionalNegDivPLaplaceLowerBound_of_pointwise
    {a b ρ : M → ℝ} {δ p : ℝ}
    (hX : ContMDiff I I.tangent 1
      (T% (fun x : M ↦
        (a x * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2)) •
          TauCeti.Manifold.mgradient I ρ x)))
    (hpt : ∀ x : M,
      b x * (ρ x) ^ (-δ) ≤
        -(TauCeti.Manifold.divergence I
          (fun y : M ↦
            (a y * ‖TauCeti.Manifold.mgradient I ρ y‖ ^ (p - 2)) •
              TauCeti.Manifold.mgradient I ρ y) x))
    (hcont_rhs : Continuous (fun x : M ↦ b x * (ρ x) ^ (-δ))) :
    HasDistributionalNegDivPLaplaceLowerBound I a b ρ δ p := by
  intro ψ hψ hψc hψ0
  let X : (x : M) → TangentSpace I x := fun x ↦
    (a x * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2)) •
      TauCeti.Manifold.mgradient I ρ x
  have hψ1 : ContMDiff I 𝓘(ℝ) 1 ψ := hψ.of_le (by simp)
  have hint_rhs :
      Integrable (fun x ↦ b x * (ρ x) ^ (-δ) * ψ x) (TauCeti.riemannianVolume I M) :=
    (hcont_rhs.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hint_div :
      Integrable (fun x ↦ ψ x * TauCeti.Manifold.divergence I X x)
        (TauCeti.riemannianVolume I M) :=
    (hψ.continuous.mul
      (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := ∞) (k := 1) (by norm_num)
        (by norm_num) (by simpa using hX)).continuous).integrable_of_hasCompactSupport
      hψc.mul_right
  have hint_neg_div :
      Integrable (fun x ↦ -(ψ x * TauCeti.Manifold.divergence I X x))
        (TauCeti.riemannianVolume I M) :=
    hint_div.neg
  have hfX : ContMDiff I I.tangent 1 (T% (fun x ↦ ψ x • X x)) :=
    ContMDiff.smul_section hψ1 hX
  have hfXc : HasCompactSupport (β := E) (fun x ↦ ψ x • X x) :=
    hψc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
  have hpt_div (x : M) : TauCeti.Manifold.divergence I (fun y ↦ ψ y • X y) x =
      ψ x * TauCeti.Manifold.divergence I X x + mvfderiv I ψ x (X x) :=
    TauCeti.Manifold.divergence_smul_function I ψ X x ((hψ1 x).mdifferentiableAt one_ne_zero)
      ((hX x).mdifferentiableAt one_ne_zero)
  have hint_mvf : Integrable (fun x ↦ mvfderiv I ψ x (X x)) (TauCeti.riemannianVolume I M) :=
    ((TauCeti.Manifold.integrable_divergence hfX hfXc).sub hint_div).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hpt_div]; ring)
  have hibp := TauCeti.Manifold.integral_mul_divergence (I := I) hψ1 hψc hX
  have hinner_eq : ∀ x, mvfderiv I ψ x (X x) =
      a x * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ (p - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I ψ x) := by
    intro x
    rw [← TauCeti.Manifold.inner_mgradient_right, inner_smul_left, RCLike.conj_to_real]
  refine ⟨hint_mvf.congr (Filter.Eventually.of_forall hinner_eq), hint_rhs, ?_⟩
  have hle : ∫ x, b x * (ρ x) ^ (-δ) * ψ x ∂TauCeti.riemannianVolume I M ≤
      ∫ x, -(ψ x * TauCeti.Manifold.divergence I X x) ∂TauCeti.riemannianVolume I M := by
    refine integral_mono hint_rhs hint_neg_div fun x ↦ ?_
    rw [← mul_neg, mul_comm (ψ x)]
    exact mul_le_mul_of_nonneg_right (hpt x) (hψ0 x)
  rw [integral_neg, hibp, neg_neg,
    show (fun x ↦ mvfderiv I ψ x (X x)) = _ from funext hinner_eq] at hle
  exact hle

end Pointwise

/-! ### Exact statement propositions for Theorems 1–8 -/

section Statements

/-- Statement of the first claimed generalized Hardy-type inequality in `arXiv:2411.07260`
on complete noncompact connected Riemannian manifolds. -/
def Theorem1Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [CompleteSpace M] [NoncompactSpace M] [ConnectedSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ a : M → ℝ) (c C : ℝ),
      0 < c →
      1 < C →
      (∀ x, 0 ≤ ρ x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      HasDistributionalLaplaceLowerBound I ρ C →
      ContMDiff I 𝓘(ℝ) 1 a →
      (∀ x, 0 ≤ a x) →
      (∀ x, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I a x)) →
      ∀ (α p : ℝ), 1 < p → 0 < C + α + 1 →
      ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x : M | ρ x ≠ 0} →
        ((C + α + 1) / p * c) ^ p *
            ∫ x, a x * (ρ x) ^ α * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
          ((C + α + 1) / p * c) ^ (p - 1) *
            ∫ x, (ρ x) ^ (α + 1) * |φ x| ^ p *
              inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I a x)
              ∂TauCeti.riemannianVolume I M ≤
          ∫ x, a x * (ρ x) ^ (α + p) *
            |inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I φ x)| ^ p
            ∂TauCeti.riemannianVolume I M

theorem theorem1Stmt_iff :
    Theorem1Stmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [CompleteSpace M] [NoncompactSpace M] [ConnectedSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ a : M → ℝ) (c C : ℝ),
          0 < c →
          1 < C →
          (∀ x, 0 ≤ ρ x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          HasDistributionalLaplaceLowerBound I ρ C →
          ContMDiff I 𝓘(ℝ) 1 a →
          (∀ x, 0 ≤ a x) →
          (∀ x, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient I ρ x)
            (TauCeti.Manifold.mgradient I a x)) →
          ∀ (α p : ℝ), 1 < p → 0 < C + α + 1 →
          ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ {x : M | ρ x ≠ 0} →
            ((C + α + 1) / p * c) ^ p *
                ∫ x, a x * (ρ x) ^ α * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
              ((C + α + 1) / p * c) ^ (p - 1) *
                ∫ x, (ρ x) ^ (α + 1) * |φ x| ^ p *
                  inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I a x)
                  ∂TauCeti.riemannianVolume I M ≤
              ∫ x, a x * (ρ x) ^ (α + p) *
                |inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I φ x)| ^ p
                ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Statement of the second claimed inequality in `arXiv:2411.07260` (constant weight `a`). -/
def Theorem2Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [CompleteSpace M] [NoncompactSpace M] [ConnectedSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ : M → ℝ) (a₀ c C : ℝ),
      0 < c →
      1 < C →
      0 ≤ a₀ →
      (∀ x, 0 ≤ ρ x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      HasDistributionalLaplaceLowerBound I ρ C →
      ∀ (α p : ℝ), 1 < p → 0 < C + α + 1 →
      ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x : M | ρ x ≠ 0} →
        ((C + α + 1) / p * c) ^ p *
            ∫ x, (ρ x) ^ α * |φ x| ^ p ∂TauCeti.riemannianVolume I M ≤
          ∫ x, (ρ x) ^ (α + p) *
            |inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I φ x)| ^ p
            ∂TauCeti.riemannianVolume I M

theorem theorem2Stmt_iff :
    Theorem2Stmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [CompleteSpace M] [NoncompactSpace M] [ConnectedSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ : M → ℝ) (a₀ c C : ℝ),
          0 < c →
          1 < C →
          0 ≤ a₀ →
          (∀ x, 0 ≤ ρ x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          HasDistributionalLaplaceLowerBound I ρ C →
          ∀ (α p : ℝ), 1 < p → 0 < C + α + 1 →
          ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ {x : M | ρ x ≠ 0} →
            ((C + α + 1) / p * c) ^ p *
                ∫ x, (ρ x) ^ α * |φ x| ^ p ∂TauCeti.riemannianVolume I M ≤
              ∫ x, (ρ x) ^ (α + p) *
                |inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I φ x)| ^ p
                ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Statement of the third claimed inequality in `arXiv:2411.07260` (`a(x) = ρ(x) ^ β`). -/
def Theorem3Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [CompleteSpace M] [NoncompactSpace M] [ConnectedSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ : M → ℝ) (c C β : ℝ),
      0 < c →
      1 < C →
      0 ≤ β →
      (∀ x, 0 ≤ ρ x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      HasDistributionalLaplaceLowerBound I ρ C →
      (∀ x, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient I ρ x)
        (TauCeti.Manifold.mgradient I (fun y ↦ (ρ y) ^ β) x)) →
      ∀ (α p : ℝ), 1 < p → 0 < C + α + 1 →
      ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x : M | ρ x ≠ 0} →
        ((C + α + 1) / p * c) ^ p *
            ∫ x, (ρ x) ^ (α + β) * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
          ((C + α + 1) / p * c) ^ (p - 1) * β *
            ∫ x, (ρ x) ^ (α + β) * |φ x| ^ p * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ 2
              ∂TauCeti.riemannianVolume I M ≤
          ∫ x, (ρ x) ^ (α + β + p) *
            |inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I φ x)| ^ p
            ∂TauCeti.riemannianVolume I M

theorem theorem3Stmt_iff :
    Theorem3Stmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [CompleteSpace M] [NoncompactSpace M] [ConnectedSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ : M → ℝ) (c C β : ℝ),
          0 < c →
          1 < C →
          0 ≤ β →
          (∀ x, 0 ≤ ρ x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          HasDistributionalLaplaceLowerBound I ρ C →
          (∀ x, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient I ρ x)
            (TauCeti.Manifold.mgradient I (fun y ↦ (ρ y) ^ β) x)) →
          ∀ (α p : ℝ), 1 < p → 0 < C + α + 1 →
          ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ {x : M | ρ x ≠ 0} →
            ((C + α + 1) / p * c) ^ p *
                ∫ x, (ρ x) ^ (α + β) * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
              ((C + α + 1) / p * c) ^ (p - 1) * β *
                ∫ x, (ρ x) ^ (α + β) * |φ x| ^ p * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ 2
                  ∂TauCeti.riemannianVolume I M ≤
              ∫ x, (ρ x) ^ (α + β + p) *
                |inner ℝ (TauCeti.Manifold.mgradient I ρ x) (TauCeti.Manifold.mgradient I φ x)| ^ p
                ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Statement of the fourth claimed inequality in `arXiv:2411.07260` (generalized
Hardy-Poincaré inequality on smooth Riemannian manifolds). -/
def Theorem4Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NoncompactSpace M] [ConnectedSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ a : M → ℝ) (c C γ δ p : ℝ),
      0 < c →
      0 < C →
      1 < p →
      ContMDiff I 𝓘(ℝ) ∞ ρ →
      (∀ x, 0 < ρ x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      ContMDiff I 𝓘(ℝ) ∞ a →
      (∀ x, 0 ≤ a x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M,
        0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) →
      HasDistributionalDivPLaplaceLowerBound I a ρ γ δ C p →
      ∀ (α : ℝ) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x : M | ρ x ≠ 0} →
        ((C + (γ + α)) / p * c) ^ p *
            ∫ x, a x * (ρ x) ^ (α - δ) * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
          ((C + (γ + α)) / p * c) ^ (p - 1) *
            ∫ x, (ρ x) ^ (α + 1) * |φ x| ^ p *
              inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)
              ∂TauCeti.riemannianVolume I M ≤
          ∫ x, a x * (ρ x) ^ (α + p) * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ p *
            ‖TauCeti.Manifold.mgradient I φ x‖ ^ p ∂TauCeti.riemannianVolume I M

theorem theorem4Stmt_iff :
    Theorem4Stmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [NoncompactSpace M] [ConnectedSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ a : M → ℝ) (c C γ δ p : ℝ),
          0 < c →
          0 < C →
          1 < p →
          ContMDiff I 𝓘(ℝ) ∞ ρ →
          (∀ x, 0 < ρ x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          ContMDiff I 𝓘(ℝ) ∞ a →
          (∀ x, 0 ≤ a x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M,
            0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) →
          HasDistributionalDivPLaplaceLowerBound I a ρ γ δ C p →
          ∀ (α : ℝ) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ {x : M | ρ x ≠ 0} →
            ((C + (γ + α)) / p * c) ^ p *
                ∫ x, a x * (ρ x) ^ (α - δ) * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
              ((C + (γ + α)) / p * c) ^ (p - 1) *
                ∫ x, (ρ x) ^ (α + 1) * |φ x| ^ p *
                  inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)
                  ∂TauCeti.riemannianVolume I M ≤
              ∫ x, a x * (ρ x) ^ (α + p) * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ p *
                ‖TauCeti.Manifold.mgradient I φ x‖ ^ p ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Statement of the fifth claimed inequality in `arXiv:2411.07260` (constant weight `a`). -/
def Theorem5Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NoncompactSpace M] [ConnectedSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ : M → ℝ) (a₀ c C γ δ p : ℝ),
      0 < c →
      0 < C →
      1 < p →
      0 ≤ a₀ →
      ContMDiff I 𝓘(ℝ) ∞ ρ →
      (∀ x, 0 < ρ x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      HasDistributionalDivPLaplaceLowerBound I (fun _ ↦ a₀) ρ γ δ C p →
      ∀ (α : ℝ) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x : M | ρ x ≠ 0} →
        ((C + α + γ) / p * c) ^ p *
            ∫ x, a₀ * (ρ x) ^ (α - δ) * |φ x| ^ p ∂TauCeti.riemannianVolume I M ≤
          ∫ x, a₀ * (ρ x) ^ (α + p) * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ p *
            ‖TauCeti.Manifold.mgradient I φ x‖ ^ p ∂TauCeti.riemannianVolume I M

theorem theorem5Stmt_iff :
    Theorem5Stmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [NoncompactSpace M] [ConnectedSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ : M → ℝ) (a₀ c C γ δ p : ℝ),
          0 < c →
          0 < C →
          1 < p →
          0 ≤ a₀ →
          ContMDiff I 𝓘(ℝ) ∞ ρ →
          (∀ x, 0 < ρ x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          HasDistributionalDivPLaplaceLowerBound I (fun _ ↦ a₀) ρ γ δ C p →
          ∀ (α : ℝ) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ {x : M | ρ x ≠ 0} →
            ((C + α + γ) / p * c) ^ p *
                ∫ x, a₀ * (ρ x) ^ (α - δ) * |φ x| ^ p ∂TauCeti.riemannianVolume I M ≤
              ∫ x, a₀ * (ρ x) ^ (α + p) * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ p *
                ‖TauCeti.Manifold.mgradient I φ x‖ ^ p ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Statement of the sixth claimed inequality in `arXiv:2411.07260` (`p = 2` and
`a(x) = ρ(x) ^ β`). -/
def Theorem6Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NoncompactSpace M] [ConnectedSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ : M → ℝ) (c C γ δ β : ℝ),
      0 < c →
      0 < C →
      0 ≤ β →
      ContMDiff I 𝓘(ℝ) ∞ ρ →
      (∀ x, 0 < ρ x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M,
        0 ≤ inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ (ρ y) ^ β) x)
          (TauCeti.Manifold.mgradient I ρ x)) →
      HasDistributionalDivPLaplaceLowerBound I (fun y ↦ (ρ y) ^ β) ρ γ δ C 2 →
      ∀ (α : ℝ) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x : M | ρ x ≠ 0} →
        ((C + α + γ) / 2 * c) ^ 2 *
            ∫ x, (ρ x) ^ (α + β - δ) * |φ x| ^ 2 ∂TauCeti.riemannianVolume I M +
          ((C + α + γ) / 2 * c) * β *
            ∫ x, (ρ x) ^ (α + β + 1) * |φ x| ^ 2 ∂TauCeti.riemannianVolume I M ≤
          ∫ x, (ρ x) ^ (α + β + 2) * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2
            ∂TauCeti.riemannianVolume I M

theorem theorem6Stmt_iff :
    Theorem6Stmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [NoncompactSpace M] [ConnectedSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ : M → ℝ) (c C γ δ β : ℝ),
          0 < c →
          0 < C →
          0 ≤ β →
          ContMDiff I 𝓘(ℝ) ∞ ρ →
          (∀ x, 0 < ρ x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M,
            0 ≤ inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ (ρ y) ^ β) x)
              (TauCeti.Manifold.mgradient I ρ x)) →
          HasDistributionalDivPLaplaceLowerBound I (fun y ↦ (ρ y) ^ β) ρ γ δ C 2 →
          ∀ (α : ℝ) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ {x : M | ρ x ≠ 0} →
            ((C + α + γ) / 2 * c) ^ 2 *
                ∫ x, (ρ x) ^ (α + β - δ) * |φ x| ^ 2 ∂TauCeti.riemannianVolume I M +
              ((C + α + γ) / 2 * c) * β *
                ∫ x, (ρ x) ^ (α + β + 1) * |φ x| ^ 2 ∂TauCeti.riemannianVolume I M ≤
              ∫ x, (ρ x) ^ (α + β + 2) * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2
                ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Joint satisfiability of the hypotheses of the seventh theorem in `arXiv:2411.07260` on a
nonempty smooth complete Riemannian manifold of dimension at least `2`. -/
def Theorem7Hypotheses : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
    (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
    (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SigmaCompactSpace M)
    (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
    (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
    (_ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x))
    (_ : IsRiemannianManifold I M)
    (_ : Nonempty M) (_ : CompleteSpace M),
    2 ≤ Module.finrank ℝ E ∧
    ∃ (ρ a b : M → ℝ) (c δ p : ℝ),
      0 < c ∧
      1 < p ∧
      ContMDiff I 𝓘(ℝ) ∞ ρ ∧
      (∀ x, 0 < ρ x) ∧
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) ∧
      Measurable a ∧
      Measurable b ∧
      (∀ x, 0 ≤ a x) ∧
      (∀ x, 0 ≤ b x) ∧
      (∀ᵐ x ∂TauCeti.riemannianVolume I M,
        0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) ∧
      HasDistributionalNegDivPLaplaceLowerBound I a b ρ δ p

theorem theorem7Hypotheses_iff :
    Theorem7Hypotheses ↔
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
        (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
        (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
        (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SigmaCompactSpace M)
        (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
        (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
        (_ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x))
        (_ : IsRiemannianManifold I M)
        (_ : Nonempty M) (_ : CompleteSpace M),
        2 ≤ Module.finrank ℝ E ∧
        ∃ (ρ a b : M → ℝ) (c δ p : ℝ),
          0 < c ∧
          1 < p ∧
          ContMDiff I 𝓘(ℝ) ∞ ρ ∧
          (∀ x, 0 < ρ x) ∧
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) ∧
          Measurable a ∧
          Measurable b ∧
          (∀ x, 0 ≤ a x) ∧
          (∀ x, 0 ≤ b x) ∧
          (∀ᵐ x ∂TauCeti.riemannianVolume I M,
            0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) ∧
          HasDistributionalNegDivPLaplaceLowerBound I a b ρ δ p :=
  Iff.rfl

/-- Incomplete-manifold variant of the seventh theorem in `arXiv:2411.07260` (retaining all
hypotheses except completeness), asserting the existence of a uniform constant `C₁ > 0` independent
of the test function `φ`. -/
def Theorem7IncompleteStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [Nonempty M] [ConnectedSpace M] [NoncompactSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ a b : M → ℝ) (c δ p : ℝ),
      0 < c →
      1 < p →
      ContMDiff I 𝓘(ℝ) ∞ ρ →
      (∀ x, 0 < ρ x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      ContMDiff I 𝓘(ℝ) ∞ a →
      Measurable b →
      (∀ x, 0 ≤ a x) →
      (∀ x, 0 ≤ b x) →
      (∀ᵐ x ∂TauCeti.riemannianVolume I M,
        0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) →
      HasDistributionalNegDivPLaplaceLowerBound I a b ρ δ p →
      ∃ C₁ : ℝ, 0 < C₁ ∧
        ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
          (C₁ / p) ^ p *
              ∫ x, b x * (ρ x) ^ (-δ) * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
            (C₁ / p) ^ (p - 1) *
              ∫ x, |φ x| ^ p *
                inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)
                ∂TauCeti.riemannianVolume I M ≤
            ∫ x, a x * ‖TauCeti.Manifold.mgradient I φ x‖ ^ p ∂TauCeti.riemannianVolume I M

theorem theorem7IncompleteStmt_iff :
    Theorem7IncompleteStmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [Nonempty M] [ConnectedSpace M] [NoncompactSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ a b : M → ℝ) (c δ p : ℝ),
          0 < c →
          1 < p →
          ContMDiff I 𝓘(ℝ) ∞ ρ →
          (∀ x, 0 < ρ x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          ContMDiff I 𝓘(ℝ) ∞ a →
          Measurable b →
          (∀ x, 0 ≤ a x) →
          (∀ x, 0 ≤ b x) →
          (∀ᵐ x ∂TauCeti.riemannianVolume I M,
            0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) →
          HasDistributionalNegDivPLaplaceLowerBound I a b ρ δ p →
          ∃ C₁ : ℝ, 0 < C₁ ∧
            ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
              (C₁ / p) ^ p *
                  ∫ x, b x * (ρ x) ^ (-δ) * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
                (C₁ / p) ^ (p - 1) *
                  ∫ x, |φ x| ^ p *
                    inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)
                    ∂TauCeti.riemannianVolume I M ≤
                ∫ x, a x * ‖TauCeti.Manifold.mgradient I φ x‖ ^ p ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- Statement of the eighth claimed inequality in `arXiv:2411.07260` on complete Riemannian
manifolds of dimension at least `2`. -/
def Theorem8Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [CompleteSpace M] [Nonempty M] [ConnectedSpace M] [NoncompactSpace M],
    2 ≤ Module.finrank ℝ E →
    ∀ (ρ a : M → ℝ) (c₁ m₁ c₂ m₂ : ℝ),
      0 < c₁ →
      0 < c₂ →
      ContMDiff I 𝓘(ℝ) ∞ ρ →
      (∀ x, 0 < ρ x) →
      (∀ x, c₁ * (ρ x) ^ m₁ ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
      (∀ x, c₂ * (ρ x) ^ m₂ ≤ TauCeti.Manifold.laplaceBeltrami I ρ x) →
      ContMDiff I 𝓘(ℝ) ∞ a →
      (∀ x, 0 ≤ a x) →
      (∀ x, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) →
      ∀ (p α : ℝ), 1 < p →
      ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        let K := c₁ ^ p * c₂
        (K / p) ^ p *
            ∫ x, a x * (ρ x) ^ (α - p * (m₁ + m₂)) * |φ x| ^ p ∂TauCeti.riemannianVolume I M +
          (K / p) ^ (p - 1) *
            ∫ x, (ρ x) ^ (α - p * m₁) * |φ x| ^ p *
              inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)
              ∂TauCeti.riemannianVolume I M ≤
          ∫ x, a x * (ρ x) ^ α * ‖TauCeti.Manifold.mgradient I φ x‖ ^ p
            ∂TauCeti.riemannianVolume I M

theorem theorem8Stmt_iff :
    Theorem8Stmt ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        [IsRiemannianManifold I M]
        [CompleteSpace M] [Nonempty M] [ConnectedSpace M] [NoncompactSpace M],
        2 ≤ Module.finrank ℝ E →
        ∀ (ρ a : M → ℝ) (c₁ m₁ c₂ m₂ : ℝ),
          0 < c₁ →
          0 < c₂ →
          ContMDiff I 𝓘(ℝ) ∞ ρ →
          (∀ x, 0 < ρ x) →
          (∀ x, c₁ * (ρ x) ^ m₁ ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) →
          (∀ x, c₂ * (ρ x) ^ m₂ ≤ TauCeti.Manifold.laplaceBeltrami I ρ x) →
          ContMDiff I 𝓘(ℝ) ∞ a →
          (∀ x, 0 ≤ a x) →
          (∀ x, 0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) →
          ∀ (p α : ℝ), 1 < p →
          ∀ (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
            let K := c₁ ^ p * c₂
            (K / p) ^ p *
                ∫ x, a x * (ρ x) ^ (α - p * (m₁ + m₂)) * |φ x| ^ p
                  ∂TauCeti.riemannianVolume I M +
              (K / p) ^ (p - 1) *
                ∫ x, (ρ x) ^ (α - p * m₁) * |φ x| ^ p *
                  inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)
                  ∂TauCeti.riemannianVolume I M ≤
              ∫ x, a x * (ρ x) ^ α * ‖TauCeti.Manifold.mgradient I φ x‖ ^ p
                ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

end Statements

end Papers.arxiv_2411_07260
