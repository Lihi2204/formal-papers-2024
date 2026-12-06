module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Ziemowit Wójcicki,
   "Takagi-van der Waerden functions in metric spaces and its Lipschitz derivatives",
   arXiv:2406.05684v2, https://arxiv.org/abs/2406.05684v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2406_05684.LipschitzDerivatives
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Borel Classification of Lipschitz Derivatives and Hahn Pairs

Formalization of Section 3 of Maslyuchenko and Wójcicki (`arXiv:2406.05684v2`) under standard Lean
axioms, establishing the Borel pointclass placement of $F_\sigma$-semicontinuous functions,
countable suprema and infima of semicontinuous functions, the semicontinuity and Hahn-pair
properties of Lipschitz derivatives, and the exact descriptive complexity of the finite and
infinite Lipschitz derivative sets.

## Main declarations

* `IsFSigmaLowerSemicontinuous`, `IsFSigmaUpperSemicontinuous`, `IsHahnPair`,
  `IsFSigmaHahnPair` (and their `ℝ≥0∞`-valued counterparts `*ENNReal`): generalized semicontinuity
  and Hahn pairs on extended-real-valued functions.
* `isGδ_preimage_Iic_of_upperSemicontinuous`, `isGδ_preimage_Ici_of_lowerSemicontinuous`,
  `IsFSigmaUpperSemicontinuous.isBoldfacePi0_three_preimage_Iic`,
  `IsFSigmaLowerSemicontinuous.isBoldfacePi0_three_preimage_Ici`: Lebesgue-type Borel classification
  of sublevel and superlevel sets.
* `isFSigmaLowerSemicontinuous_iSup_of_upperSemicontinuous`,
  `isFSigmaUpperSemicontinuous_iInf_of_lowerSemicontinuous`: countable suprema and infima of
  semicontinuous functions.
* `lowerSemicontinuous_supBigLipBall`, `upperSemicontinuous_infBigLipBall`,
  `isHahnPairENNReal_infBigLipBall_supBigLipBall`, `isFSigmaUpperSemicontinuousENNReal_bigLipDeriv`,
  `isFSigmaLowerSemicontinuousENNReal_littleLipDeriv`,
  `isFSigmaHahnPairENNReal_littleLipDeriv_bigLipDeriv`, `upperSemicontinuous_localLipDeriv`:
  semicontinuity and Hahn-pair properties of Lipschitz derivatives.
* `isBoldfaceSigma0_two_bigLipFiniteSet`, `isGδ_bigLipInfiniteSet`,
  `isBoldfaceSigma0_three_littleLipFiniteSet`, `isBoldfacePi0_three_littleLipInfiniteSet`,
  `isOpen_localLipFiniteSet`, `isClosed_localLipInfiniteSet`: Borel classification of the finite
  and infinite Lipschitz derivative sets.

## Source correspondence

* Section 3, Definition 3 (`main.tex`, lines 440–450).
* Section 3, Proposition 3.1 (`main.tex`, lines 451–458).
* Section 3, Proposition 3.2 (`main.tex`, lines 460–466).
* Section 3, Proposition 3.3 and Remark 3.4 (`main.tex`, lines 468–549, 565–566).
* Section 3, Proposition 3.4 and Remark 3.5 (`main.tex`, lines 554–566).
-/

public section

noncomputable section

open Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_05684

/-! ### Generalized semicontinuity and Hahn pairs -/

section SemicontinuityDefs

private lemma preimage_coe_ennreal_Ioi_ennreal {X : Type*} (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Ioi (c : EReal) = f ⁻¹' Set.Ioi c := by ext x; simp

private lemma preimage_coe_ennreal_Iio_ennreal {X : Type*} (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Iio (c : EReal) = f ⁻¹' Set.Iio c := by ext x; simp

private lemma preimage_coe_ennreal_Ici_ennreal {X : Type*} (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Ici (c : EReal) = f ⁻¹' Set.Ici c := by ext x; simp

private lemma preimage_coe_ennreal_Iic_ennreal {X : Type*} (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Iic (c : EReal) = f ⁻¹' Set.Iic c := by ext x; simp

private lemma preimage_coe_ennreal_Ioi_of_neg {X : Type*} (f : X → ℝ≥0∞) {r : ℝ} (hr : r < 0) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Ioi (r : EReal) = Set.univ := by
  ext x
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
  exact (EReal.coe_neg'.2 hr).trans_le (EReal.coe_ennreal_nonneg (f x))

private lemma preimage_coe_ennreal_Ioi_of_nonneg {X : Type*} (f : X → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Ioi (r : EReal) = f ⁻¹' Set.Ioi (ENNReal.ofReal r) := by
  ext x
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Ioi]
  have hcoe : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
  rw [← hcoe, EReal.coe_ennreal_lt_coe_ennreal_iff]

private lemma preimage_coe_ennreal_Iio_of_nonpos {X : Type*} (f : X → ℝ≥0∞) {r : ℝ} (hr : r ≤ 0) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Iio (r : EReal) = ∅ := by
  ext x
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false,
    not_lt]
  exact (EReal.coe_nonpos.2 hr).trans (EReal.coe_ennreal_nonneg (f x))

private lemma preimage_coe_ennreal_Iio_of_pos {X : Type*} (f : X → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (ENNReal.toEReal ∘ f) ⁻¹' Set.Iio (r : EReal) = f ⁻¹' Set.Iio (ENNReal.ofReal r) := by
  ext x
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Iio]
  have hcoe : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr.le]
  rw [← hcoe, EReal.coe_ennreal_lt_coe_ennreal_iff]

private lemma forall_preimage_coe_ennreal_Ioi_iff {X : Type*} (P : Set X → Prop)
    (hEmpty : P ∅) (hUniv : P Set.univ) (f : X → ℝ≥0∞) :
    (∀ γ : EReal, P ((ENNReal.toEReal ∘ f) ⁻¹' Set.Ioi γ)) ↔
      ∀ c : ℝ≥0∞, P (f ⁻¹' Set.Ioi c) := by
  refine ⟨fun h c ↦ ?_, fun h γ ↦ ?_⟩
  · rw [← preimage_coe_ennreal_Ioi_ennreal]; exact h (c : EReal)
  · cases γ using EReal.rec with
    | bot =>
      have heq : (ENNReal.toEReal ∘ f) ⁻¹' Set.Ioi (⊥ : EReal) = Set.univ := by ext x; simp
      rwa [heq]
    | coe r =>
      rcases lt_or_ge r 0 with hr | hr
      · rwa [preimage_coe_ennreal_Ioi_of_neg f hr]
      · rw [preimage_coe_ennreal_Ioi_of_nonneg f hr]; exact h (ENNReal.ofReal r)
    | top =>
      have heq : (ENNReal.toEReal ∘ f) ⁻¹' Set.Ioi (⊤ : EReal) = ∅ := by ext x; simp
      rwa [heq]

private lemma forall_preimage_coe_ennreal_Iio_iff {X : Type*} (P : Set X → Prop)
    (hEmpty : P ∅) (f : X → ℝ≥0∞) :
    (∀ γ : EReal, P ((ENNReal.toEReal ∘ f) ⁻¹' Set.Iio γ)) ↔
      ∀ c : ℝ≥0∞, P (f ⁻¹' Set.Iio c) := by
  refine ⟨fun h c ↦ ?_, fun h γ ↦ ?_⟩
  · rw [← preimage_coe_ennreal_Iio_ennreal]; exact h (c : EReal)
  · cases γ using EReal.rec with
    | bot =>
      have heq : (ENNReal.toEReal ∘ f) ⁻¹' Set.Iio (⊥ : EReal) = ∅ := by ext x; simp
      rwa [heq]
    | coe r =>
      rcases le_or_gt r 0 with hr | hr
      · rwa [preimage_coe_ennreal_Iio_of_nonpos f hr]
      · rw [preimage_coe_ennreal_Iio_of_pos f hr]; exact h (ENNReal.ofReal r)
    | top =>
      rw [← EReal.coe_ennreal_top, preimage_coe_ennreal_Iio_ennreal]; exact h ⊤

variable {X : Type*} [TopologicalSpace X]

/-- A function `f : X → EReal` is lower semicontinuous if and only if `f ⁻¹' Set.Ioi γ` is open
for every `γ : EReal`. -/
theorem lowerSemicontinuous_iff_isOpen_preimage_Ioi {f : X → EReal} :
    LowerSemicontinuous f ↔ ∀ γ : EReal, IsOpen (f ⁻¹' Set.Ioi γ) :=
  lowerSemicontinuous_iff_isOpen_preimage

/-- A function `f : X → EReal` is upper semicontinuous if and only if `f ⁻¹' Set.Iio γ` is open
for every `γ : EReal`. -/
theorem upperSemicontinuous_iff_isOpen_preimage_Iio {f : X → EReal} :
    UpperSemicontinuous f ↔ ∀ γ : EReal, IsOpen (f ⁻¹' Set.Iio γ) :=
  upperSemicontinuous_iff_isOpen_preimage

/-- An extended-real-valued function `f : X → EReal` is `$F_\sigma$-lower semicontinuous` if
`f ⁻¹' Set.Ioi γ` belongs to $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) for every `γ : EReal`. -/
@[nolint defsWithUnderscore]
def IsFSigmaLowerSemicontinuous (f : X → EReal) : Prop :=
  ∀ γ : EReal, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Ioi γ)

/-- An extended-real-valued function `f : X → EReal` is `$F_\sigma$-upper semicontinuous` if
`f ⁻¹' Set.Iio γ` belongs to $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) for every `γ : EReal`. -/
@[nolint defsWithUnderscore]
def IsFSigmaUpperSemicontinuous (f : X → EReal) : Prop :=
  ∀ γ : EReal, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Iio γ)

/-- A pair `(f, g)` of functions `X → EReal` is a `pair of Hahn` if `f ≤ g`, `f` is upper
semicontinuous, and `g` is lower semicontinuous. -/
@[nolint defsWithUnderscore]
def IsHahnPair (f g : X → EReal) : Prop :=
  (∀ x : X, f x ≤ g x) ∧ UpperSemicontinuous f ∧ LowerSemicontinuous g

/-- A pair `(f, g)` of functions `X → EReal` is an `$F_\sigma$-pair of Hahn` if `f ≤ g`, `f` is
`$F_\sigma$-lower semicontinuous`, and `g` is `$F_\sigma$-upper semicontinuous`. -/
@[nolint defsWithUnderscore]
def IsFSigmaHahnPair (f g : X → EReal) : Prop :=
  (∀ x : X, f x ≤ g x) ∧ IsFSigmaLowerSemicontinuous f ∧ IsFSigmaUpperSemicontinuous g

/-- Characterization of `IsFSigmaLowerSemicontinuous`. -/
@[simp]
theorem isFSigmaLowerSemicontinuous_iff {f : X → EReal} :
    IsFSigmaLowerSemicontinuous f ↔
      ∀ γ : EReal, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Ioi γ) :=
  Iff.rfl

/-- Definitional unfolding of `IsFSigmaLowerSemicontinuous`. -/
theorem isFSigmaLowerSemicontinuous_def (f : X → EReal) :
    IsFSigmaLowerSemicontinuous f =
      ∀ γ : EReal, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Ioi γ) :=
  propext isFSigmaLowerSemicontinuous_iff

/-- Characterization of `IsFSigmaUpperSemicontinuous`. -/
@[simp]
theorem isFSigmaUpperSemicontinuous_iff {f : X → EReal} :
    IsFSigmaUpperSemicontinuous f ↔
      ∀ γ : EReal, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Iio γ) :=
  Iff.rfl

/-- Definitional unfolding of `IsFSigmaUpperSemicontinuous`. -/
theorem isFSigmaUpperSemicontinuous_def (f : X → EReal) :
    IsFSigmaUpperSemicontinuous f =
      ∀ γ : EReal, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Iio γ) :=
  propext isFSigmaUpperSemicontinuous_iff

/-- Characterization of `IsHahnPair`. -/
@[simp]
theorem isHahnPair_iff {f g : X → EReal} :
    IsHahnPair f g ↔
      (∀ x : X, f x ≤ g x) ∧ UpperSemicontinuous f ∧ LowerSemicontinuous g :=
  Iff.rfl

/-- Definitional unfolding of `IsHahnPair`. -/
theorem isHahnPair_def (f g : X → EReal) :
    IsHahnPair f g =
      ((∀ x : X, f x ≤ g x) ∧ UpperSemicontinuous f ∧ LowerSemicontinuous g) :=
  propext isHahnPair_iff

/-- Characterization of `IsFSigmaHahnPair`. -/
@[simp]
theorem isFSigmaHahnPair_iff {f g : X → EReal} :
    IsFSigmaHahnPair f g ↔
      (∀ x : X, f x ≤ g x) ∧ IsFSigmaLowerSemicontinuous f ∧ IsFSigmaUpperSemicontinuous g :=
  Iff.rfl

/-- Definitional unfolding of `IsFSigmaHahnPair`. -/
theorem isFSigmaHahnPair_def (f g : X → EReal) :
    IsFSigmaHahnPair f g =
      ((∀ x : X, f x ≤ g x) ∧ IsFSigmaLowerSemicontinuous f ∧ IsFSigmaUpperSemicontinuous g) :=
  propext isFSigmaHahnPair_iff

/-- A function `f : X → ℝ≥0∞` is `$F_\sigma$-lower semicontinuous` if `ENNReal.toEReal ∘ f` is
`$F_\sigma$-lower semicontinuous`. -/
@[nolint defsWithUnderscore]
def IsFSigmaLowerSemicontinuousENNReal (f : X → ℝ≥0∞) : Prop :=
  IsFSigmaLowerSemicontinuous (ENNReal.toEReal ∘ f)

/-- A function `f : X → ℝ≥0∞` is `$F_\sigma$-upper semicontinuous` if `ENNReal.toEReal ∘ f` is
`$F_\sigma$-upper semicontinuous`. -/
@[nolint defsWithUnderscore]
def IsFSigmaUpperSemicontinuousENNReal (f : X → ℝ≥0∞) : Prop :=
  IsFSigmaUpperSemicontinuous (ENNReal.toEReal ∘ f)

/-- A pair `(f, g)` of functions `X → ℝ≥0∞` is a `pair of Hahn` if
`(ENNReal.toEReal ∘ f, ENNReal.toEReal ∘ g)` is a pair of Hahn. -/
@[nolint defsWithUnderscore]
def IsHahnPairENNReal (f g : X → ℝ≥0∞) : Prop :=
  IsHahnPair (ENNReal.toEReal ∘ f) (ENNReal.toEReal ∘ g)

/-- A pair `(f, g)` of functions `X → ℝ≥0∞` is an `$F_\sigma$-pair of Hahn` if
`(ENNReal.toEReal ∘ f, ENNReal.toEReal ∘ g)` is an `$F_\sigma$-pair of Hahn`. -/
@[nolint defsWithUnderscore]
def IsFSigmaHahnPairENNReal (f g : X → ℝ≥0∞) : Prop :=
  IsFSigmaHahnPair (ENNReal.toEReal ∘ f) (ENNReal.toEReal ∘ g)

/-- Characterization of `IsFSigmaLowerSemicontinuousENNReal`. -/
@[simp]
theorem isFSigmaLowerSemicontinuousENNReal_iff {f : X → ℝ≥0∞} :
    IsFSigmaLowerSemicontinuousENNReal f ↔ IsFSigmaLowerSemicontinuous (ENNReal.toEReal ∘ f) :=
  Iff.rfl

/-- Characterization of `IsFSigmaUpperSemicontinuousENNReal`. -/
@[simp]
theorem isFSigmaUpperSemicontinuousENNReal_iff {f : X → ℝ≥0∞} :
    IsFSigmaUpperSemicontinuousENNReal f ↔ IsFSigmaUpperSemicontinuous (ENNReal.toEReal ∘ f) :=
  Iff.rfl

/-- Characterization of `IsHahnPairENNReal`. -/
@[simp]
theorem isHahnPairENNReal_iff {f g : X → ℝ≥0∞} :
    IsHahnPairENNReal f g ↔ IsHahnPair (ENNReal.toEReal ∘ f) (ENNReal.toEReal ∘ g) :=
  Iff.rfl

/-- Characterization of `IsFSigmaHahnPairENNReal`. -/
@[simp]
theorem isFSigmaHahnPairENNReal_iff {f g : X → ℝ≥0∞} :
    IsFSigmaHahnPairENNReal f g ↔ IsFSigmaHahnPair (ENNReal.toEReal ∘ f) (ENNReal.toEReal ∘ g) :=
  Iff.rfl

/-- Composing `f : X → ℝ≥0∞` with `ENNReal.toEReal` preserves lower semicontinuity. -/
theorem lowerSemicontinuous_coe_ennreal_iff {f : X → ℝ≥0∞} :
    LowerSemicontinuous (ENNReal.toEReal ∘ f) ↔ LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isOpen_preimage, lowerSemicontinuous_iff_isOpen_preimage]
  exact forall_preimage_coe_ennreal_Ioi_iff IsOpen isOpen_empty isOpen_univ f

/-- Composing `f : X → ℝ≥0∞` with `ENNReal.toEReal` preserves upper semicontinuity. -/
theorem upperSemicontinuous_coe_ennreal_iff {f : X → ℝ≥0∞} :
    UpperSemicontinuous (ENNReal.toEReal ∘ f) ↔ UpperSemicontinuous f := by
  rw [upperSemicontinuous_iff_isOpen_preimage, upperSemicontinuous_iff_isOpen_preimage]
  exact forall_preimage_coe_ennreal_Iio_iff IsOpen isOpen_empty f

/-- Characterization of `IsFSigmaLowerSemicontinuousENNReal` via `ℝ≥0∞` thresholds. -/
theorem isFSigmaLowerSemicontinuousENNReal_iff_forall_ennreal {f : X → ℝ≥0∞} :
    IsFSigmaLowerSemicontinuousENNReal f ↔
      ∀ c : ℝ≥0∞, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Ioi c) :=
  forall_preimage_coe_ennreal_Ioi_iff (Descriptive.IsBoldfaceSigma0 2)
    Descriptive.IsBoldfaceSigma0.empty Descriptive.IsBoldfaceSigma0.univ f

/-- Characterization of `IsFSigmaUpperSemicontinuousENNReal` via `ℝ≥0∞` thresholds. -/
theorem isFSigmaUpperSemicontinuousENNReal_iff_forall_ennreal {f : X → ℝ≥0∞} :
    IsFSigmaUpperSemicontinuousENNReal f ↔
      ∀ c : ℝ≥0∞, Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Iio c) :=
  forall_preimage_coe_ennreal_Iio_iff (Descriptive.IsBoldfaceSigma0 2)
    Descriptive.IsBoldfaceSigma0.empty f

/-- Characterization of `IsHahnPairENNReal` directly on `ℝ≥0∞`-valued functions. -/
theorem isHahnPairENNReal_iff_ennreal {f g : X → ℝ≥0∞} :
    IsHahnPairENNReal f g ↔
      (∀ x : X, f x ≤ g x) ∧ UpperSemicontinuous f ∧ LowerSemicontinuous g := by
  simp [IsHahnPairENNReal, upperSemicontinuous_coe_ennreal_iff,
    lowerSemicontinuous_coe_ennreal_iff]

/-- Characterization of `IsFSigmaHahnPairENNReal` directly on `ℝ≥0∞`-valued functions. -/
theorem isFSigmaHahnPairENNReal_iff_ennreal {f g : X → ℝ≥0∞} :
    IsFSigmaHahnPairENNReal f g ↔
      (∀ x : X, f x ≤ g x) ∧ IsFSigmaLowerSemicontinuousENNReal f ∧
        IsFSigmaUpperSemicontinuousENNReal g := by
  simp [IsFSigmaHahnPairENNReal, IsFSigmaLowerSemicontinuousENNReal,
    IsFSigmaUpperSemicontinuousENNReal]

end SemicontinuityDefs

/-! ### Lebesgue classification of semicontinuous functions (Proposition 3.1) -/

section LebesgueClassification

private lemma exists_nat_inv_succ_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, (div_lt_iff₀ (by positivity)).2 ?_⟩
  have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hn
  nlinarith

private lemma preimage_Iic_bot_eq_iInter {X : Type*} (f : X → EReal) :
    f ⁻¹' Set.Iic (⊥ : EReal) = ⋂ n : ℕ, f ⁻¹' Set.Iio ((-(n : ℝ)) : EReal) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_iInter, Set.mem_Iio]
  refine ⟨fun hfx n ↦ hfx ▸ EReal.bot_lt_coe _, fun h ↦ ?_⟩
  induction hfx : f x with
  | bot => rfl
  | coe r =>
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have h1 := h n; rw [hfx] at h1
    exact absurd (h1.trans (EReal.coe_lt_coe_iff.2 (by linarith))) (lt_irrefl _)
  | top => have h0 := h 0; rw [hfx] at h0; exact absurd h0 not_top_lt

private lemma preimage_Iic_coe_eq_iInter {X : Type*} (f : X → EReal) (r : ℝ) :
    f ⁻¹' Set.Iic (r : EReal) =
      ⋂ n : ℕ, f ⁻¹' Set.Iio ((r + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_Iio]
  refine ⟨fun hxr n ↦ hxr.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r (by positivity))),
    fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨y, hry, hyx⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
  obtain ⟨n, hn⟩ := exists_nat_inv_succ_lt (sub_pos.2 (EReal.coe_lt_coe_iff.1 hry))
  have hbound : ((r + 1 / (n + 1 : ℝ) : ℝ) : EReal) < f x :=
    (EReal.coe_lt_coe_iff.2 (by linarith)).trans hyx
  exact absurd ((h n).trans hbound) (lt_irrefl _)

private lemma preimage_Ici_top_eq_iInter {X : Type*} (g : X → EReal) :
    g ⁻¹' Set.Ici (⊤ : EReal) = ⋂ n : ℕ, g ⁻¹' Set.Ioi ((n : ℝ) : EReal) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici, top_le_iff, Set.mem_iInter, Set.mem_Ioi]
  refine ⟨fun hgx n ↦ hgx ▸ EReal.coe_lt_top _, fun h ↦ ?_⟩
  induction hgx : g x with
  | bot => have h0 := h 0; rw [hgx] at h0; exact absurd h0 not_lt_bot
  | coe r =>
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have h1 := h n; rw [hgx] at h1
    exact absurd ((EReal.coe_lt_coe_iff.2 hn).trans h1) (lt_irrefl _)
  | top => rfl

private lemma preimage_Ici_coe_eq_iInter {X : Type*} (g : X → EReal) (r : ℝ) :
    g ⁻¹' Set.Ici (r : EReal) =
      ⋂ n : ℕ, g ⁻¹' Set.Ioi ((r - 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
  refine ⟨fun hrx n ↦ lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (sub_lt_self r (by positivity))) hrx,
    fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨y, hxy, hyr⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
  obtain ⟨n, hn⟩ := exists_nat_inv_succ_lt (sub_pos.2 (EReal.coe_lt_coe_iff.1 hyr))
  have hbound : g x < ((r - 1 / (n + 1 : ℝ) : ℝ) : EReal) :=
    hxy.trans (EReal.coe_lt_coe_iff.2 (by linarith))
  exact absurd (hbound.trans (h n)) (lt_irrefl _)

variable {X : Type*} [TopologicalSpace X]

/-- If `f : X → EReal` is upper semicontinuous, then `f ⁻¹' Set.Iic γ` is a $G_\delta$ set for
every `γ : EReal`. -/
theorem isGδ_preimage_Iic_of_upperSemicontinuous {f : X → EReal} (hf : UpperSemicontinuous f)
    (γ : EReal) : IsGδ (f ⁻¹' Set.Iic γ) := by
  rw [upperSemicontinuous_iff_isOpen_preimage_Iio] at hf
  cases γ using EReal.rec with
  | bot => rw [preimage_Iic_bot_eq_iInter]; exact IsGδ.iInter_of_isOpen fun _ ↦ hf _
  | coe r => rw [preimage_Iic_coe_eq_iInter]; exact IsGδ.iInter_of_isOpen fun _ ↦ hf _
  | top =>
    have heq : f ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by ext x; simp
    rw [heq]; exact isOpen_univ.isGδ

/-- If `f : X → EReal` is upper semicontinuous, then `f ⁻¹' Set.Ioi γ` belongs to
$\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) for every `γ : EReal`. -/
theorem isBoldfaceSigma0_two_preimage_Ioi_of_upperSemicontinuous {f : X → EReal}
    (hf : UpperSemicontinuous f) (γ : EReal) :
    Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Ioi γ) := by
  have hcompl : (f ⁻¹' Set.Iic γ)ᶜ = f ⁻¹' Set.Ioi γ := by rw [← Set.preimage_compl, Set.compl_Iic]
  rw [← hcompl, Descriptive.isBoldfaceSigma0_compl_iff, Descriptive.isBoldfacePi0_two_iff_isGδ]
  exact isGδ_preimage_Iic_of_upperSemicontinuous hf γ

/-- If `g : X → EReal` is lower semicontinuous, then `g ⁻¹' Set.Ici γ` is a $G_\delta$ set for
every `γ : EReal`. -/
theorem isGδ_preimage_Ici_of_lowerSemicontinuous {g : X → EReal} (hg : LowerSemicontinuous g)
    (γ : EReal) : IsGδ (g ⁻¹' Set.Ici γ) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage_Ioi] at hg
  cases γ using EReal.rec with
  | bot =>
    have heq : g ⁻¹' Set.Ici (⊥ : EReal) = Set.univ := by ext x; simp
    rw [heq]; exact isOpen_univ.isGδ
  | coe r => rw [preimage_Ici_coe_eq_iInter]; exact IsGδ.iInter_of_isOpen fun _ ↦ hg _
  | top => rw [preimage_Ici_top_eq_iInter]; exact IsGδ.iInter_of_isOpen fun _ ↦ hg _

/-- If `g : X → EReal` is lower semicontinuous, then `g ⁻¹' Set.Iio γ` belongs to
$\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) for every `γ : EReal`. -/
theorem isBoldfaceSigma0_two_preimage_Iio_of_lowerSemicontinuous {g : X → EReal}
    (hg : LowerSemicontinuous g) (γ : EReal) :
    Descriptive.IsBoldfaceSigma0 2 (g ⁻¹' Set.Iio γ) := by
  have hcompl : (g ⁻¹' Set.Ici γ)ᶜ = g ⁻¹' Set.Iio γ := by rw [← Set.preimage_compl, Set.compl_Ici]
  rw [← hcompl, Descriptive.isBoldfaceSigma0_compl_iff, Descriptive.isBoldfacePi0_two_iff_isGδ]
  exact isGδ_preimage_Ici_of_lowerSemicontinuous hg γ

/-- If `f : X → EReal` is `$F_\sigma$-upper semicontinuous`, then `f ⁻¹' Set.Iic γ` belongs to
$\boldsymbol{\Pi}^0_3$ ($F_{\sigma\delta}$) for every `γ : EReal`. -/
theorem IsFSigmaUpperSemicontinuous.isBoldfacePi0_three_preimage_Iic {f : X → EReal}
    (hf : IsFSigmaUpperSemicontinuous f) (γ : EReal) :
    Descriptive.IsBoldfacePi0 3 (f ⁻¹' Set.Iic γ) := by
  cases γ using EReal.rec with
  | bot =>
    rw [preimage_Iic_bot_eq_iInter]
    exact Descriptive.IsBoldfacePi0.iInter_nat fun _ ↦ (hf _).isBoldfacePi0_succ
  | coe r =>
    rw [preimage_Iic_coe_eq_iInter]
    exact Descriptive.IsBoldfacePi0.iInter_nat fun _ ↦ (hf _).isBoldfacePi0_succ
  | top =>
    have heq : f ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by ext x; simp
    rw [heq]; exact Descriptive.IsBoldfacePi0.univ

/-- If `f : X → EReal` is `$F_\sigma$-upper semicontinuous`, then `f ⁻¹' Set.Ioi γ` belongs to
$\boldsymbol{\Sigma}^0_3$ ($G_{\delta\sigma}$) for every `γ : EReal`. -/
theorem IsFSigmaUpperSemicontinuous.isBoldfaceSigma0_three_preimage_Ioi {f : X → EReal}
    (hf : IsFSigmaUpperSemicontinuous f) (γ : EReal) :
    Descriptive.IsBoldfaceSigma0 3 (f ⁻¹' Set.Ioi γ) := by
  have hcompl : (f ⁻¹' Set.Iic γ)ᶜ = f ⁻¹' Set.Ioi γ := by rw [← Set.preimage_compl, Set.compl_Iic]
  rw [← hcompl, Descriptive.isBoldfaceSigma0_compl_iff]
  exact hf.isBoldfacePi0_three_preimage_Iic γ

/-- If `g : X → EReal` is `$F_\sigma$-lower semicontinuous`, then `g ⁻¹' Set.Ici γ` belongs to
$\boldsymbol{\Pi}^0_3$ ($F_{\sigma\delta}$) for every `γ : EReal`. -/
theorem IsFSigmaLowerSemicontinuous.isBoldfacePi0_three_preimage_Ici {g : X → EReal}
    (hg : IsFSigmaLowerSemicontinuous g) (γ : EReal) :
    Descriptive.IsBoldfacePi0 3 (g ⁻¹' Set.Ici γ) := by
  cases γ using EReal.rec with
  | bot =>
    have heq : g ⁻¹' Set.Ici (⊥ : EReal) = Set.univ := by ext x; simp
    rw [heq]; exact Descriptive.IsBoldfacePi0.univ
  | coe r =>
    rw [preimage_Ici_coe_eq_iInter]
    exact Descriptive.IsBoldfacePi0.iInter_nat fun _ ↦ (hg _).isBoldfacePi0_succ
  | top =>
    rw [preimage_Ici_top_eq_iInter]
    exact Descriptive.IsBoldfacePi0.iInter_nat fun _ ↦ (hg _).isBoldfacePi0_succ

/-- If `g : X → EReal` is `$F_\sigma$-lower semicontinuous`, then `g ⁻¹' Set.Iio γ` belongs to
$\boldsymbol{\Sigma}^0_3$ ($G_{\delta\sigma}$) for every `γ : EReal`. -/
theorem IsFSigmaLowerSemicontinuous.isBoldfaceSigma0_three_preimage_Iio {g : X → EReal}
    (hg : IsFSigmaLowerSemicontinuous g) (γ : EReal) :
    Descriptive.IsBoldfaceSigma0 3 (g ⁻¹' Set.Iio γ) := by
  have hcompl : (g ⁻¹' Set.Ici γ)ᶜ = g ⁻¹' Set.Iio γ := by rw [← Set.preimage_compl, Set.compl_Ici]
  rw [← hcompl, Descriptive.isBoldfaceSigma0_compl_iff]
  exact hg.isBoldfacePi0_three_preimage_Ici γ

/-- If `f : X → ℝ≥0∞` is upper semicontinuous, then `f ⁻¹' Set.Iic γ` is a $G_\delta$ set for
every `γ : ℝ≥0∞`. -/
theorem isGδ_preimage_Iic_ennreal_of_upperSemicontinuous {f : X → ℝ≥0∞}
    (hf : UpperSemicontinuous f) (γ : ℝ≥0∞) : IsGδ (f ⁻¹' Set.Iic γ) := by
  rw [← preimage_coe_ennreal_Iic_ennreal]
  exact isGδ_preimage_Iic_of_upperSemicontinuous (upperSemicontinuous_coe_ennreal_iff.2 hf)
    (γ : EReal)

/-- If `f : X → ℝ≥0∞` is upper semicontinuous, then `f ⁻¹' Set.Ioi γ` belongs to
$\boldsymbol{\Sigma}^0_2$ for every `γ : ℝ≥0∞`. -/
theorem isBoldfaceSigma0_two_preimage_Ioi_ennreal_of_upperSemicontinuous {f : X → ℝ≥0∞}
    (hf : UpperSemicontinuous f) (γ : ℝ≥0∞) :
    Descriptive.IsBoldfaceSigma0 2 (f ⁻¹' Set.Ioi γ) := by
  rw [← preimage_coe_ennreal_Ioi_ennreal]
  exact isBoldfaceSigma0_two_preimage_Ioi_of_upperSemicontinuous
    (upperSemicontinuous_coe_ennreal_iff.2 hf) (γ : EReal)

/-- If `g : X → ℝ≥0∞` is lower semicontinuous, then `g ⁻¹' Set.Ici γ` is a $G_\delta$ set for
every `γ : ℝ≥0∞`. -/
theorem isGδ_preimage_Ici_ennreal_of_lowerSemicontinuous {g : X → ℝ≥0∞}
    (hg : LowerSemicontinuous g) (γ : ℝ≥0∞) : IsGδ (g ⁻¹' Set.Ici γ) := by
  rw [← preimage_coe_ennreal_Ici_ennreal]
  exact isGδ_preimage_Ici_of_lowerSemicontinuous (lowerSemicontinuous_coe_ennreal_iff.2 hg)
    (γ : EReal)

/-- If `g : X → ℝ≥0∞` is lower semicontinuous, then `g ⁻¹' Set.Iio γ` belongs to
$\boldsymbol{\Sigma}^0_2$ for every `γ : ℝ≥0∞`. -/
theorem isBoldfaceSigma0_two_preimage_Iio_ennreal_of_lowerSemicontinuous {g : X → ℝ≥0∞}
    (hg : LowerSemicontinuous g) (γ : ℝ≥0∞) :
    Descriptive.IsBoldfaceSigma0 2 (g ⁻¹' Set.Iio γ) := by
  rw [← preimage_coe_ennreal_Iio_ennreal]
  exact isBoldfaceSigma0_two_preimage_Iio_of_lowerSemicontinuous
    (lowerSemicontinuous_coe_ennreal_iff.2 hg) (γ : EReal)

/-- If `f : X → ℝ≥0∞` is `$F_\sigma$-upper semicontinuous`, then `f ⁻¹' Set.Iic γ` belongs to
$\boldsymbol{\Pi}^0_3$ for every `γ : ℝ≥0∞`. -/
theorem IsFSigmaUpperSemicontinuousENNReal.isBoldfacePi0_three_preimage_Iic {f : X → ℝ≥0∞}
    (hf : IsFSigmaUpperSemicontinuousENNReal f) (γ : ℝ≥0∞) :
    Descriptive.IsBoldfacePi0 3 (f ⁻¹' Set.Iic γ) := by
  rw [← preimage_coe_ennreal_Iic_ennreal]
  exact IsFSigmaUpperSemicontinuous.isBoldfacePi0_three_preimage_Iic hf (γ : EReal)

/-- If `f : X → ℝ≥0∞` is `$F_\sigma$-upper semicontinuous`, then `f ⁻¹' Set.Ioi γ` belongs to
$\boldsymbol{\Sigma}^0_3$ for every `γ : ℝ≥0∞`. -/
theorem IsFSigmaUpperSemicontinuousENNReal.isBoldfaceSigma0_three_preimage_Ioi {f : X → ℝ≥0∞}
    (hf : IsFSigmaUpperSemicontinuousENNReal f) (γ : ℝ≥0∞) :
    Descriptive.IsBoldfaceSigma0 3 (f ⁻¹' Set.Ioi γ) := by
  rw [← preimage_coe_ennreal_Ioi_ennreal]
  exact IsFSigmaUpperSemicontinuous.isBoldfaceSigma0_three_preimage_Ioi hf (γ : EReal)

/-- If `g : X → ℝ≥0∞` is `$F_\sigma$-lower semicontinuous`, then `g ⁻¹' Set.Ici γ` belongs to
$\boldsymbol{\Pi}^0_3$ for every `γ : ℝ≥0∞`. -/
theorem IsFSigmaLowerSemicontinuousENNReal.isBoldfacePi0_three_preimage_Ici {g : X → ℝ≥0∞}
    (hg : IsFSigmaLowerSemicontinuousENNReal g) (γ : ℝ≥0∞) :
    Descriptive.IsBoldfacePi0 3 (g ⁻¹' Set.Ici γ) := by
  rw [← preimage_coe_ennreal_Ici_ennreal]
  exact IsFSigmaLowerSemicontinuous.isBoldfacePi0_three_preimage_Ici hg (γ : EReal)

/-- If `g : X → ℝ≥0∞` is `$F_\sigma$-lower semicontinuous`, then `g ⁻¹' Set.Iio γ` belongs to
$\boldsymbol{\Sigma}^0_3$ for every `γ : ℝ≥0∞`. -/
theorem IsFSigmaLowerSemicontinuousENNReal.isBoldfaceSigma0_three_preimage_Iio {g : X → ℝ≥0∞}
    (hg : IsFSigmaLowerSemicontinuousENNReal g) (γ : ℝ≥0∞) :
    Descriptive.IsBoldfaceSigma0 3 (g ⁻¹' Set.Iio γ) := by
  rw [← preimage_coe_ennreal_Iio_ennreal]
  exact IsFSigmaLowerSemicontinuous.isBoldfaceSigma0_three_preimage_Iio hg (γ : EReal)

end LebesgueClassification

/-! ### Suprema and infima of semicontinuous sequences (Proposition 3.2) -/

section SupremaInfima

variable {X : Type*} [TopologicalSpace X]

/-- The pointwise supremum of a sequence of upper semicontinuous functions `X → EReal` is
`$F_\sigma$-lower semicontinuous`. -/
theorem isFSigmaLowerSemicontinuous_iSup_of_upperSemicontinuous {fSeq : ℕ → X → EReal}
    (hfSeq : ∀ n : ℕ, UpperSemicontinuous (fSeq n)) {f : X → EReal}
    (hf : ∀ x : X, f x = ⨆ n : ℕ, fSeq n x) :
    IsFSigmaLowerSemicontinuous f := by
  intro γ
  have heq : f ⁻¹' Set.Ioi γ = ⋃ n : ℕ, (fSeq n) ⁻¹' Set.Ioi γ := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, hf x, lt_iSup_iff, Set.mem_iUnion]
  rw [heq]
  exact Descriptive.IsBoldfaceSigma0.iUnion_nat fun n ↦
    isBoldfaceSigma0_two_preimage_Ioi_of_upperSemicontinuous (hfSeq n) γ

/-- The pointwise infimum of a sequence of lower semicontinuous functions `X → EReal` is
`$F_\sigma$-upper semicontinuous`. -/
theorem isFSigmaUpperSemicontinuous_iInf_of_lowerSemicontinuous {fSeq : ℕ → X → EReal}
    (hfSeq : ∀ n : ℕ, LowerSemicontinuous (fSeq n)) {f : X → EReal}
    (hf : ∀ x : X, f x = ⨅ n : ℕ, fSeq n x) :
    IsFSigmaUpperSemicontinuous f := by
  intro γ
  have heq : f ⁻¹' Set.Iio γ = ⋃ n : ℕ, (fSeq n) ⁻¹' Set.Iio γ := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, hf x, iInf_lt_iff, Set.mem_iUnion]
  rw [heq]
  exact Descriptive.IsBoldfaceSigma0.iUnion_nat fun n ↦
    isBoldfaceSigma0_two_preimage_Iio_of_lowerSemicontinuous (hfSeq n) γ

/-- The pointwise supremum of a sequence of upper semicontinuous functions `X → ℝ≥0∞` is
`$F_\sigma$-lower semicontinuous`. -/
theorem isFSigmaLowerSemicontinuousENNReal_iSup_of_upperSemicontinuous {fSeq : ℕ → X → ℝ≥0∞}
    (hfSeq : ∀ n : ℕ, UpperSemicontinuous (fSeq n)) {f : X → ℝ≥0∞}
    (hf : ∀ x : X, f x = ⨆ n : ℕ, fSeq n x) :
    IsFSigmaLowerSemicontinuousENNReal f := by
  rw [isFSigmaLowerSemicontinuousENNReal_iff_forall_ennreal]
  intro c
  have heq : f ⁻¹' Set.Ioi c = ⋃ n : ℕ, (fSeq n) ⁻¹' Set.Ioi c := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, hf x, lt_iSup_iff, Set.mem_iUnion]
  rw [heq]
  exact Descriptive.IsBoldfaceSigma0.iUnion_nat fun n ↦
    isBoldfaceSigma0_two_preimage_Ioi_ennreal_of_upperSemicontinuous (hfSeq n) c

/-- The pointwise infimum of a sequence of lower semicontinuous functions `X → ℝ≥0∞` is
`$F_\sigma$-upper semicontinuous`. -/
theorem isFSigmaUpperSemicontinuousENNReal_iInf_of_lowerSemicontinuous {fSeq : ℕ → X → ℝ≥0∞}
    (hfSeq : ∀ n : ℕ, LowerSemicontinuous (fSeq n)) {f : X → ℝ≥0∞}
    (hf : ∀ x : X, f x = ⨅ n : ℕ, fSeq n x) :
    IsFSigmaUpperSemicontinuousENNReal f := by
  rw [isFSigmaUpperSemicontinuousENNReal_iff_forall_ennreal]
  intro c
  have heq : f ⁻¹' Set.Iio c = ⋃ n : ℕ, (fSeq n) ⁻¹' Set.Iio c := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iio, hf x, iInf_lt_iff, Set.mem_iUnion]
  rw [heq]
  exact Descriptive.IsBoldfaceSigma0.iUnion_nat fun n ↦
    isBoldfaceSigma0_two_preimage_Iio_ennreal_of_lowerSemicontinuous (hfSeq n) c

end SupremaInfima

/-! ### Semicontinuity and Hahn pairs for Lipschitz derivatives (Proposition 3.3 & Remark 3.4) -/

section LipschitzSemicontinuity

private lemma exists_real_gt_and_ofReal_lt {a : ℝ} {γ : ℝ≥0∞}
    (hγ : ENNReal.ofReal a < γ) : ∃ b : ℝ, a < b ∧ ENNReal.ofReal b < γ := by
  by_cases htop : γ = ⊤
  · subst htop; exact ⟨a + 1, lt_add_one a, ENNReal.ofReal_lt_top⟩
  · have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos (pos_of_gt hγ).ne' htop
    have ha_lt : a < γ.toReal := by
      nth_rw 1 [← ENNReal.ofReal_toReal htop] at hγ
      exact (ENNReal.ofReal_lt_ofReal_iff hγ_pos).1 hγ
    refine ⟨(a + γ.toReal) / 2, by linarith, ?_⟩
    nth_rw 2 [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- For a continuous function `f : X → Y` and `r > 0`, the upper radial envelope
`x ↦ supBigLipBall f x r` is lower semicontinuous. -/
theorem lowerSemicontinuous_supBigLipBall {f : X → Y} (hf : Continuous f) {r : ℝ} (_hr : 0 < r) :
    LowerSemicontinuous (fun x : X ↦ supBigLipBall f x r) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro γ
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  simp only [Set.mem_preimage, Set.mem_Ioi, supBigLipBall_def] at hx₀
  obtain ⟨ρ, h1⟩ := lt_iSup_iff.1 hx₀
  obtain ⟨hρ0, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hρr, hlt⟩ := lt_iSup_iff.1 h2
  rw [bigLipBall_def] at hlt
  obtain ⟨u, h3⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hu, hquot⟩ := lt_iSup_iff.1 h3
  have hρ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 hρ0
  have hmul_lt : γ * ENNReal.ofReal ρ < edist (f u) (f x₀) := by
    have hmul := ENNReal.mul_lt_mul_right hρ_pos.ne' ENNReal.ofReal_ne_top hquot
    rw [ENNReal.mul_div_cancel' (fun h ↦ absurd h hρ_pos.ne')
      (fun h ↦ absurd h ENNReal.ofReal_ne_top), mul_comm] at hmul
    exact hmul
  have hreal_lt : (γ * ENNReal.ofReal ρ).toReal < dist (f u) (f x₀) := by
    rw [dist_edist]
    exact ENNReal.toReal_strict_mono (edist_ne_top (f u) (f x₀)) hmul_lt
  have hγ_ne_top : γ ≠ ⊤ :=
    ne_top_of_lt (hquot.trans (ENNReal.div_lt_top (edist_ne_top _ _) hρ_pos.ne'))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0.le] at hreal_lt
  let step : ℝ :=
    min ((r - ρ) / 2) ((dist (f u) (f x₀) - γ.toReal * ρ) / (2 * (γ.toReal + 1)))
  have hstep_pos : 0 < step :=
    lt_min (half_pos (sub_pos.2 hρr)) (div_pos (sub_pos.2 hreal_lt) (by positivity))
  let ρ₁ : ℝ := ρ + step
  have hρρ₁ : ρ < ρ₁ := lt_add_of_pos_right ρ hstep_pos
  have hρ₁r : ρ₁ < r := by have : step ≤ (r - ρ) / 2 := min_le_left _ _; linarith
  have hγρ₁ : γ.toReal * ρ₁ < dist (f u) (f x₀) := by
    have hmul : step * (2 * (γ.toReal + 1)) ≤ dist (f u) (f x₀) - γ.toReal * ρ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [ENNReal.toReal_nonneg (a := γ)]
  let ε : ℝ := dist (f u) (f x₀) - γ.toReal * ρ₁
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.1 hf.continuousAt ε (sub_pos.2 hγρ₁)
  refine ⟨min (ρ₁ - ρ) δ₀, lt_min (sub_pos.2 hρρ₁) hδ₀, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, lt_min_iff] at hx
  have hux₁ : u ∈ Metric.ball x ρ₁ := by
    rw [Metric.mem_ball] at hu ⊢
    calc dist u x ≤ dist u x₀ + dist x₀ x := dist_triangle u x₀ x
      _ = dist u x₀ + dist x x₀ := by rw [dist_comm x₀ x]
      _ < ρ + (ρ₁ - ρ) := add_lt_add hu hx.1
      _ = ρ₁ := add_sub_cancel ρ ρ₁
  have hfu : γ.toReal * ρ₁ < dist (f u) (f x) := by
    have htri := dist_triangle (f u) (f x) (f x₀)
    have hfx : dist (f x) (f x₀) < ε := hcont hx.2
    dsimp [ε] at hfx; linarith
  have hρ₁_pos : 0 < ρ₁ := hρ0.trans hρρ₁
  have hγ_mul_lt : γ * ENNReal.ofReal ρ₁ < edist (f u) (f x) := by
    have hof : ENNReal.ofReal (γ.toReal * ρ₁) < edist (f u) (f x) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff
        ((mul_nonneg ENNReal.toReal_nonneg hρ₁_pos.le).trans_lt hfu)).2 hfu
    rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hγ_ne_top] at hof
  have hρ₁_epos : (0 : ℝ≥0∞) < ENNReal.ofReal ρ₁ := ENNReal.ofReal_pos.2 hρ₁_pos
  have hdiv_lt : γ < edist (f u) (f x) / ENNReal.ofReal ρ₁ := by
    have hdiv := ENNReal.div_lt_div_right hρ₁_epos.ne' ENNReal.ofReal_ne_top hγ_mul_lt
    rwa [ENNReal.mul_div_cancel_right hρ₁_epos.ne' ENNReal.ofReal_ne_top] at hdiv
  simp only [Set.mem_preimage, Set.mem_Ioi, supBigLipBall_def]
  refine hdiv_lt.trans_le (le_iSup₂_of_le ρ₁ hρ₁_pos (le_iSup_of_le hρ₁r ?_))
  rw [bigLipBall_def]; exact le_iSup₂_of_le u hux₁ le_rfl

/-- For a continuous function `f : X → Y` and `r > 0`, the lower radial envelope
`x ↦ infBigLipBall f x r` is upper semicontinuous. -/
theorem upperSemicontinuous_infBigLipBall {f : X → Y} (hf : Continuous f) {r : ℝ} (_hr : 0 < r) :
    UpperSemicontinuous (fun x : X ↦ infBigLipBall f x r) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro γ
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  simp only [Set.mem_preimage, Set.mem_Iio, infBigLipBall_def] at hx₀
  obtain ⟨ρ, h1⟩ := iInf_lt_iff.1 hx₀
  obtain ⟨hρ0, h2⟩ := iInf_lt_iff.1 h1
  obtain ⟨hρr, hlt⟩ := iInf_lt_iff.1 h2
  have hb_ne_top : bigLipBall f x₀ ρ ≠ ⊤ := ne_top_of_lt hlt
  set M : ℝ := (bigLipBall f x₀ ρ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = bigLipBall f x₀ ρ := ENNReal.ofReal_toReal hb_ne_top
  obtain ⟨γ₁, hMγ₁, hγ₁γ⟩ := exists_real_gt_and_ofReal_lt (hM_eq.symm ▸ hlt)
  have hγ₁_pos : 0 < γ₁ := hM_nonneg.trans_lt hMγ₁
  obtain ⟨γ₂, hγ₁γ₂, hγ₂γ⟩ := exists_real_gt_and_ofReal_lt hγ₁γ
  have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans hγ₁γ₂
  let ρ₁ : ℝ := (γ₁ / γ₂) * ρ
  have hρ₁_pos : 0 < ρ₁ := mul_pos (div_pos hγ₁_pos hγ₂_pos) hρ0
  have hρ₁ρ : ρ₁ < ρ := mul_lt_of_lt_one_left hρ0 ((div_lt_one hγ₂_pos).2 hγ₁γ₂)
  have hγ₂ρ₁ : γ₂ * ρ₁ = γ₁ * ρ := by
    dsimp [ρ₁]; rw [← mul_assoc, mul_div_cancel₀ _ hγ₂_pos.ne']
  let ε : ℝ := (γ₁ - M) * ρ
  obtain ⟨δ₀, hδ₀, hcont⟩ :=
    Metric.continuousAt_iff.1 hf.continuousAt ε (mul_pos (sub_pos.2 hMγ₁) hρ0)
  refine ⟨min (ρ - ρ₁) δ₀, lt_min (sub_pos.2 hρ₁ρ) hδ₀, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, lt_min_iff] at hx
  have hb_le : bigLipBall f x ρ₁ ≤ ENNReal.ofReal γ₂ := by
    rw [bigLipBall_def]
    refine iSup₂_le fun u hu ↦ ?_
    have hu₀ : u ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball] at hu ⊢
      calc dist u x₀ ≤ dist u x + dist x x₀ := dist_triangle u x x₀
        _ < ρ₁ + (ρ - ρ₁) := add_lt_add hu hx.1
        _ = ρ := add_sub_cancel ρ₁ ρ
    have hquot_le : edist (f u) (f x₀) / ENNReal.ofReal ρ ≤ ENNReal.ofReal M := by
      rw [hM_eq, bigLipBall_def]; exact le_iSup₂_of_le u hu₀ le_rfl
    have hρ_epos : (0 : ℝ≥0∞) < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 hρ0
    have hed_le : edist (f u) (f x₀) ≤ ENNReal.ofReal (M * ρ) := by
      rw [ENNReal.ofReal_mul hM_nonneg]
      exact (ENNReal.div_le_iff_le_mul (Or.inl hρ_epos.ne') (Or.inl ENNReal.ofReal_ne_top)).1
        hquot_le
    have hdist_u₀ : dist (f u) (f x₀) ≤ M * ρ := by
      rw [dist_edist]
      exact ((ENNReal.toReal_le_toReal (edist_ne_top _ _) ENNReal.ofReal_ne_top).2 hed_le).trans
        (ENNReal.toReal_ofReal (mul_nonneg hM_nonneg hρ0.le)).le
    have hdist_ux : dist (f u) (f x) ≤ γ₂ * ρ₁ := by
      have htri := dist_triangle (f u) (f x₀) (f x)
      have hdist_x₀ : dist (f x₀) (f x) < ε := by rw [dist_comm]; exact hcont hx.2
      dsimp [ε] at hdist_x₀; linarith
    have hed_ux : edist (f u) (f x) ≤ ENNReal.ofReal γ₂ * ENNReal.ofReal ρ₁ := by
      rw [← ENNReal.ofReal_mul hγ₂_pos.le, edist_dist]; exact ENNReal.ofReal_le_ofReal hdist_ux
    have hρ₁_epos : (0 : ℝ≥0∞) < ENNReal.ofReal ρ₁ := ENNReal.ofReal_pos.2 hρ₁_pos
    exact (ENNReal.div_le_iff_le_mul (Or.inl hρ₁_epos.ne') (Or.inl ENNReal.ofReal_ne_top)).2
      hed_ux
  simp only [Set.mem_preimage, Set.mem_Iio, infBigLipBall_def]
  exact (iInf₂_le_of_le ρ₁ hρ₁_pos (iInf_le_of_le (hρ₁ρ.trans hρr) hb_le)).trans_lt hγ₂γ

/-- For a continuous function `f : X → Y` and `r > 0`,
`(infBigLipBall f · r, supBigLipBall f · r)` is a pair of Hahn. -/
theorem isHahnPairENNReal_infBigLipBall_supBigLipBall {f : X → Y} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) :
    IsHahnPairENNReal (fun x : X ↦ infBigLipBall f x r) (fun x : X ↦ supBigLipBall f x r) := by
  rw [isHahnPairENNReal_iff_ennreal]
  exact ⟨fun x ↦ infBigLipBall_le_supBigLipBall f x hr,
    upperSemicontinuous_infBigLipBall hf hr, lowerSemicontinuous_supBigLipBall hf hr⟩

/-- Representation of `bigLipDeriv f x` as the countable infimum
`⨅ n : ℕ, supBigLipBall f x (1 / (n + 1))`. -/
theorem bigLipDeriv_eq_iInf_nat_supBigLipBall (f : X → Y) (x : X) :
    bigLipDeriv f x = ⨅ n : ℕ, supBigLipBall f x (1 / (n + 1 : ℝ)) := by
  rw [bigLipDeriv_eq_iInf_supBigLipBall]
  refine le_antisymm (le_iInf fun n ↦ iInf₂_le_of_le (1 / (n + 1 : ℝ)) (by positivity) le_rfl) ?_
  refine le_iInf₂ fun r hr ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_inv_succ_lt hr
  exact iInf_le_of_le n (supBigLipBall_mono f x hn.le)

/-- Representation of `littleLipDeriv f x` as the countable supremum
`⨆ n : ℕ, infBigLipBall f x (1 / (n + 1))`. -/
theorem littleLipDeriv_eq_iSup_nat_infBigLipBall (f : X → Y) (x : X) :
    littleLipDeriv f x = ⨆ n : ℕ, infBigLipBall f x (1 / (n + 1 : ℝ)) := by
  rw [littleLipDeriv_eq_iSup_infBigLipBall]
  refine le_antisymm ?_ (iSup_le fun n ↦ le_iSup₂_of_le (1 / (n + 1 : ℝ)) (by positivity) le_rfl)
  refine iSup₂_le fun r hr ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_inv_succ_lt hr
  exact le_iSup_of_le n (infBigLipBall_anti f x hn.le)

/-- For a continuous function `f : X → Y`, `bigLipDeriv f` is `$F_\sigma$-upper semicontinuous`. -/
theorem isFSigmaUpperSemicontinuousENNReal_bigLipDeriv {f : X → Y} (hf : Continuous f) :
    IsFSigmaUpperSemicontinuousENNReal (bigLipDeriv f) :=
  isFSigmaUpperSemicontinuousENNReal_iInf_of_lowerSemicontinuous
    (fun n ↦ lowerSemicontinuous_supBigLipBall hf (by positivity))
    (bigLipDeriv_eq_iInf_nat_supBigLipBall f)

/-- For a continuous function `f : X → Y`, `littleLipDeriv f` is
`$F_\sigma$-lower semicontinuous`. -/
theorem isFSigmaLowerSemicontinuousENNReal_littleLipDeriv {f : X → Y} (hf : Continuous f) :
    IsFSigmaLowerSemicontinuousENNReal (littleLipDeriv f) :=
  isFSigmaLowerSemicontinuousENNReal_iSup_of_upperSemicontinuous
    (fun n ↦ upperSemicontinuous_infBigLipBall hf (by positivity))
    (littleLipDeriv_eq_iSup_nat_infBigLipBall f)

/-- For a continuous function `f : X → Y`, `(littleLipDeriv f, bigLipDeriv f)` is an
`$F_\sigma$-pair of Hahn`. -/
theorem isFSigmaHahnPairENNReal_littleLipDeriv_bigLipDeriv {f : X → Y} (hf : Continuous f) :
    IsFSigmaHahnPairENNReal (littleLipDeriv f) (bigLipDeriv f) := by
  rw [isFSigmaHahnPairENNReal_iff_ennreal]
  exact ⟨littleLipDeriv_le_bigLipDeriv f,
    isFSigmaLowerSemicontinuousENNReal_littleLipDeriv hf,
    isFSigmaUpperSemicontinuousENNReal_bigLipDeriv hf⟩

/-- For any (not necessarily continuous) function `f : X → Y`, `localLipDeriv f` is upper
semicontinuous. -/
theorem upperSemicontinuous_localLipDeriv (f : X → Y) :
    UpperSemicontinuous (localLipDeriv f) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro γ
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  simp only [Set.mem_preimage, Set.mem_Iio, localLipDeriv_eq_iInf] at hx₀
  obtain ⟨r, h1⟩ := iInf_lt_iff.1 hx₀
  obtain ⟨hr, hlt⟩ := iInf_lt_iff.1 h1
  let ϱ : ℝ := r / 2
  have hϱ : 0 < ϱ := half_pos hr
  refine ⟨ϱ, hϱ, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball] at hx
  have hball_le : localLipBall f x ϱ ≤ localLipBall f x₀ r := by
    rw [localLipBall_def, localLipBall_def]
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    have hu₀ : u ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball] at hu ⊢
      calc dist u x₀ ≤ dist u x + dist x x₀ := dist_triangle u x x₀
        _ < ϱ + ϱ := add_lt_add hu hx
        _ = r := add_halves r
    have hv₀ : v ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball] at hv ⊢
      calc dist v x₀ ≤ dist v x + dist x x₀ := dist_triangle v x x₀
        _ < ϱ + ϱ := add_lt_add hv hx
        _ = r := add_halves r
    exact le_iSup₂_of_le u hu₀ (le_iSup₂_of_le v hv₀ (le_iSup_of_le huv le_rfl))
  simp only [Set.mem_preimage, Set.mem_Iio, localLipDeriv_eq_iInf]
  exact (iInf₂_le_of_le ϱ hϱ hball_le).trans_lt hlt

end LipschitzSemicontinuity

/-! ### Borel classification of finite and infinite Lipschitz derivative sets (Proposition 3.4) -/

section DerivativeSetsBorel

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- For a continuous function `f : X → Y`, `bigLipFiniteSet f` belongs to $\boldsymbol{\Sigma}^0_2$
($F_\sigma$). -/
theorem isBoldfaceSigma0_two_bigLipFiniteSet {f : X → Y} (hf : Continuous f) :
    Descriptive.IsBoldfaceSigma0 2 (bigLipFiniteSet f) := by
  have heq : bigLipFiniteSet f = (bigLipDeriv f) ⁻¹' Set.Iio ⊤ := by ext x; simp
  rw [heq]
  exact isFSigmaUpperSemicontinuousENNReal_iff_forall_ennreal.1
    (isFSigmaUpperSemicontinuousENNReal_bigLipDeriv hf) ⊤

/-- For a continuous function `f : X → Y`, `bigLipInfiniteSet f` is a $G_\delta$ set. -/
theorem isGδ_bigLipInfiniteSet {f : X → Y} (hf : Continuous f) :
    IsGδ (bigLipInfiniteSet f) := by
  rw [← compl_bigLipFiniteSet, ← Descriptive.isBoldfacePi0_two_iff_isGδ,
    Descriptive.isBoldfacePi0_compl_iff]
  exact isBoldfaceSigma0_two_bigLipFiniteSet hf

/-- For a continuous function `f : X → Y`, `littleLipFiniteSet f` belongs to
$\boldsymbol{\Sigma}^0_3$ ($G_{\delta\sigma}$). -/
theorem isBoldfaceSigma0_three_littleLipFiniteSet {f : X → Y} (hf : Continuous f) :
    Descriptive.IsBoldfaceSigma0 3 (littleLipFiniteSet f) := by
  have heq : littleLipFiniteSet f = (littleLipDeriv f) ⁻¹' Set.Iio ⊤ := by ext x; simp
  rw [heq]
  exact (isFSigmaLowerSemicontinuousENNReal_littleLipDeriv hf).isBoldfaceSigma0_three_preimage_Iio ⊤

/-- For a continuous function `f : X → Y`, `littleLipInfiniteSet f` belongs to
$\boldsymbol{\Pi}^0_3$ ($F_{\sigma\delta}$). -/
theorem isBoldfacePi0_three_littleLipInfiniteSet {f : X → Y} (hf : Continuous f) :
    Descriptive.IsBoldfacePi0 3 (littleLipInfiniteSet f) := by
  rw [← compl_littleLipFiniteSet, Descriptive.isBoldfacePi0_compl_iff]
  exact isBoldfaceSigma0_three_littleLipFiniteSet hf

/-- For any (not necessarily continuous) function `f : X → Y`, `localLipFiniteSet f` is open. -/
theorem isOpen_localLipFiniteSet (f : X → Y) :
    IsOpen (localLipFiniteSet f) := by
  have heq : localLipFiniteSet f = (localLipDeriv f) ⁻¹' Set.Iio ⊤ := by ext x; simp
  rw [heq]
  exact (upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_localLipDeriv f)) ⊤

/-- For any (not necessarily continuous) function `f : X → Y`, `localLipInfiniteSet f` is
closed. -/
theorem isClosed_localLipInfiniteSet (f : X → Y) :
    IsClosed (localLipInfiniteSet f) := by
  rw [← compl_localLipFiniteSet]
  exact isClosed_compl_iff.2 (isOpen_localLipFiniteSet f)

end DerivativeSetsBorel

end Papers.arxiv_2406_05684
