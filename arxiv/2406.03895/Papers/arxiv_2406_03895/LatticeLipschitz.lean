module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Arnau, Jose M. Calabuig, Ezgi
   Erdoğan, Enrique A. Sánchez Pérez, "Lattice Lipschitz superposition operators on Banach
   function spaces", arXiv:2406.03895, https://arxiv.org/abs/2406.03895. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import PaperLib.MeasureTheory.OptimalTransport.LipschitzFree

import PaperLib.SetTheory.Descriptive.VitaliSet
import Mathlib.MeasureTheory.Function.Floor

/-!
# Lattice Lipschitz Superposition Operators on Banach Function Spaces: Foundations

Formalization of Sections 2 and 3 of R. Arnau, J. M. Calabuig, E. Erdoğan, and
E. A. Sánchez Pérez, *Lattice Lipschitz superposition operators on Banach function spaces*
(`main.tex`): lattice Lipschitz operators into `L⁰(μ)` and between
Köthe function spaces, indicator commutation and disjoint additivity, simple and pointwise
`LipZero` superposition operators, McShane–rational Lipschitz kernel selection, the erratum
disproof and repaired predual-measurability characterizations, and non-separability /
non-strong-measurability counterexamples.

## Main declarations

- `IsLatticeLipschitzL0With`, `IsLatticeLipschitzL0`, `IsLatticeLipschitzWith`,
  `IsLatticeLipschitz`, `isLatticeLipschitzWith_iff_comp_toAEEqFun`,
  `isLatticeLipschitz_iff_comp_toAEEqFun`, `isLatticeLipschitzL0With_max_zero_iff_le_mul`,
  `isLatticeLipschitzL0With_iff_le_mk_mul`.
- `IsLatticeLipschitzL0.coeFn_apply_indicator_ae`,
  `IsLatticeLipschitzL0.apply_indicator_add_indicator_of_ae_disjoint`,
  `IsLatticeLipschitzL0.apply_indicator_add_indicator_of_disjoint`,
  `IsLatticeLipschitz.apply_indicator`,
  `IsLatticeLipschitz.apply_indicator_add_indicator_of_ae_disjoint`,
  `IsLatticeLipschitz.apply_indicator_add_indicator_of_disjoint`.
- `invOneAddAbsOp`, `isLatticeLipschitzWith_one_invOneAddAbsOp`, `memLp_top_norm_simpleFunc`,
  `simpleSuperpositionOp`, `isLatticeLipschitzWith_simpleSuperpositionOp`, `superpositionL0`,
  `isLatticeLipschitzL0With_superpositionL0`,
  `isLatticeLipschitzL0_superpositionL0_of_aestronglyMeasurable`,
  `isLatticeLipschitzL0_superpositionL0_of_weaklyMeasurable`.
- `exists_lipschitz_rep_of_isLatticeLipschitzL0With`, `completedIccVolume`,
  `not_exists_lipZero_rep_invOneAddAbsOp_Icc`,
  `isLatticeLipschitzL0_and_map_zero_iff_exists_lipZero`,
  `isLatticeLipschitzL0_iff_exists_add_lipZero`.
- `lipZeroSepBddQuarter`, `dist_lipZeroSepBddQuarter_ge_quarter`, `norm_lipZeroSepFamily_quarter`,
  `weightedLpTopSubmodule`, `WeightedLpTopGerm`, `weightedMulOp`, `abs_weightedMulOp_sub_le`,
  `not_aemeasurable_linearEmbed_comp`, `exists_nonmeasurable_bounded_weight_Icc`,
  `lipZeroSepRangeQuarter`, `lipZeroSepIndicator`, `not_stronglyMeasurable_lipZeroSepIndicator`,
  `not_aestronglyMeasurable_lipZeroSepIndicator`, `countSepSuperpositionOp`,
  `isLatticeLipschitzWith_countSepSuperpositionOp`, `dyadicLipZeroMap`,
  `measurable_toLipZeroDual_dyadicLipZeroMap`, `dyadicSuperpositionOp`,
  `isLatticeLipschitzWith_dyadicSuperpositionOp`, `not_aestronglyMeasurable_dyadicLipZeroMap`,
  `dyadicLipZeroMap_lp_one_Icc`.

## Source correspondence

- `\label{def:lattice_lips}` (`lines 169–179`): `IsLatticeLipschitzL0With`,
  `IsLatticeLipschitzL0`, `IsLatticeLipschitzWith`, `IsLatticeLipschitz`,
  `isLatticeLipschitzL0With_max_zero_iff_le_mul`, `isLatticeLipschitzL0With_iff_le_mk_mul`.
- `\label{propo:llips_basic_X}` (`lines 203–212`): `IsLatticeLipschitzL0.coeFn_apply_indicator_ae`,
  `IsLatticeLipschitzL0.apply_indicator_add_indicator_of_disjoint`,
  `IsLatticeLipschitz.apply_indicator`,
  `IsLatticeLipschitz.apply_indicator_add_indicator_of_disjoint`.
- `\label{ex:first_const}` (`lines 344–361`): `invOneAddAbsOp`, `invOneAddAbsOp_zero`,
  `isLatticeLipschitzWith_one_invOneAddAbsOp`, `isLatticeLipschitz_invOneAddAbsOp`.
- `\label{simplef}` (`lines 399–407`): `memLp_top_norm_simpleFunc`, `simpleSuperpositionOp`,
  `isLatticeLipschitzWith_simpleSuperpositionOp`.
- `\label{lemma:rep}`(i) (`lines 432–441`) & `\label{coromeasu}` (`lines 693–696`):
  `superpositionL0`, `isLatticeLipschitzL0_superpositionL0_of_aestronglyMeasurable`,
  `isLatticeLipschitzL0_superpositionL0_of_stronglyMeasurable`,
  `isLatticeLipschitzL0_superpositionL0_of_ae_weaklyMeasurable`,
  `isLatticeLipschitzL0_superpositionL0_of_weaklyMeasurable`.
- `lines 508–522`: `WeightedLpTopGerm`, `weightedMulOp`, `abs_weightedMulOp_sub_le`,
  `not_aemeasurable_linearEmbed_comp`, `exists_nonmeasurable_bounded_weight_Icc`.
- `\label{remsep}` (`lines 528–544`): `lipZeroSepBddQuarter`,
  `dist_lipZeroSepBddQuarter_ge_quarter`, `norm_lipZeroSepFamily_quarter`.
- `lines 548–580`: `lipZeroSepIndicator`, `not_stronglyMeasurable_lipZeroSepIndicator`,
  `not_aestronglyMeasurable_lipZeroSepIndicator`, `countSepSuperpositionOp`,
  `isLatticeLipschitzWith_countSepSuperpositionOp`.
- `\label{lem:def_Phi}` (`lines 592–601`): `exists_lipschitz_rep_of_isLatticeLipschitzL0With`.
- `\label{theo:carac_Phi}` (`lines 658–662`): `not_exists_lipZero_rep_invOneAddAbsOp_Icc`,
  `isLatticeLipschitzL0_and_map_zero_iff_exists_lipZero`,
  `isLatticeLipschitzL0_iff_exists_add_lipZero`.
- `lines 703–747`: `dyadicLipZeroMap`, `measurable_toLipZeroDual_dyadicLipZeroMap`,
  `dyadicSuperpositionOp`, `isLatticeLipschitzWith_dyadicSuperpositionOp`,
  `not_aestronglyMeasurable_dyadicLipZeroMap`, `not_stronglyMeasurable_dyadicLipZeroMap`,
  `dyadicLipZeroMap_lp_one_Icc`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2406_03895

/-! ### 1. Lattice Lipschitz Operators into `L⁰(μ)` and Köthe Function Spaces -/

section Definitions
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

/-- An operator `T : X → (Ω →ₘ[μ] ℝ)` from a Köthe function space `X` into `L⁰(μ)` is
*lattice Lipschitz with bound function* `K : Ω → ℝ` if `K ≥ 0` pointwise and
`|T f ω - T g ω| ≤ K ω * |toAEEqFun f ω - toAEEqFun g ω|` holds `μ`-almost everywhere. -/
def IsLatticeLipschitzL0With (K : Ω → ℝ) (T : X → (Ω →ₘ[μ] ℝ)) : Prop :=
  (∀ ω, 0 ≤ K ω) ∧ ∀ f g : X, ∀ᵐ ω ∂μ,
    |T f ω - T g ω| ≤ K ω * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω -
      KoetheFunctionSpace.toAEEqFun (μ := μ) g ω|
theorem isLatticeLipschitzL0With_def (K : Ω → ℝ) (T : X → (Ω →ₘ[μ] ℝ)) :
    IsLatticeLipschitzL0With μ K T = ((∀ ω, 0 ≤ K ω) ∧ ∀ f g : X, ∀ᵐ ω ∂μ,
      |T f ω - T g ω| ≤ K ω * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω -
        KoetheFunctionSpace.toAEEqFun (μ := μ) g ω|) := by rfl
@[grind =] theorem isLatticeLipschitzL0With_iff {K : Ω → ℝ} {T : X → (Ω →ₘ[μ] ℝ)} :
    IsLatticeLipschitzL0With μ K T ↔ (∀ ω, 0 ≤ K ω) ∧ ∀ f g : X, ∀ᵐ ω ∂μ,
      |T f ω - T g ω| ≤ K ω * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω -
        KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| := by rfl

/-- An operator `T : X → (Ω →ₘ[μ] ℝ)` is *lattice Lipschitz* if it satisfies
`IsLatticeLipschitzL0With μ K T` for some nonnegative bound function `K : Ω → ℝ`. -/
def IsLatticeLipschitzL0 (T : X → (Ω →ₘ[μ] ℝ)) : Prop :=
  ∃ K : Ω → ℝ, IsLatticeLipschitzL0With μ K T
theorem isLatticeLipschitzL0_def (T : X → (Ω →ₘ[μ] ℝ)) :
    IsLatticeLipschitzL0 μ T = ∃ K : Ω → ℝ, IsLatticeLipschitzL0With μ K T := by rfl
@[grind =] theorem isLatticeLipschitzL0_iff {T : X → (Ω →ₘ[μ] ℝ)} :
    IsLatticeLipschitzL0 μ T ↔ ∃ K : Ω → ℝ, IsLatticeLipschitzL0With μ K T := by rfl

/-- Order characterization of `IsLatticeLipschitzL0With` in `L⁰(μ)` when the bound is given by a
nonnegative equivalence class `K_ae : Ω →ₘ[μ] ℝ`. -/
theorem isLatticeLipschitzL0With_max_zero_iff_le_mul {K_ae : Ω →ₘ[μ] ℝ} (hK : 0 ≤ K_ae)
    {T : X → (Ω →ₘ[μ] ℝ)} :
    IsLatticeLipschitzL0With μ (fun ω ↦ max (K_ae ω) 0) T ↔
      ∀ f g : X, |T f - T g| ≤ K_ae * |KoetheFunctionSpace.toAEEqFun (μ := μ) f -
        KoetheFunctionSpace.toAEEqFun (μ := μ) g| := by
  have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  have hK_nn : ∀ᵐ ω ∂μ, 0 ≤ K_ae ω := by
    filter_upwards [AEEqFun.coeFn_le.mpr hK, h0_ae] with ω hω h0; rwa [h0, Pi.zero_apply] at hω
  have hpair (f g : X) : ∀ᵐ ω ∂μ,
      ((|T f - T g| : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = |T f ω - T g ω| ∧
      ((K_ae * |KoetheFunctionSpace.toAEEqFun (μ := μ) f -
        KoetheFunctionSpace.toAEEqFun (μ := μ) g| : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω =
        max (K_ae ω) 0 * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω -
          KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| := by
    filter_upwards [hK_nn, AEEqFun.coeFn_abs (T f - T g), AEEqFun.coeFn_sub (T f) (T g),
      AEEqFun.coeFn_mul K_ae
        |KoetheFunctionSpace.toAEEqFun (μ := μ) f - KoetheFunctionSpace.toAEEqFun (μ := μ) g|,
      AEEqFun.coeFn_abs
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f - KoetheFunctionSpace.toAEEqFun (μ := μ) g),
      AEEqFun.coeFn_sub (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g)] with ω hKω ha₁ hs₁ hm ha₂ hs₂
    exact ⟨by rw [ha₁, hs₁, Pi.sub_apply],
      by rw [hm, Pi.mul_apply, max_eq_left hKω, ha₂, hs₂, Pi.sub_apply]⟩
  rw [isLatticeLipschitzL0With_iff]
  refine ⟨fun ⟨_, hfg⟩ f g ↦ AEEqFun.coeFn_le.mp ?_,
    fun h ↦ ⟨fun _ ↦ le_max_right _ _, fun f g ↦ ?_⟩⟩
  · filter_upwards [hfg f g, hpair f g] with ω hω ⟨h₁, h₂⟩; rwa [h₁, h₂]
  · filter_upwards [AEEqFun.coeFn_le.mpr (h f g), hpair f g] with ω hω ⟨h₁, h₂⟩; rwa [h₁, h₂] at hω

/-- Order characterization of `IsLatticeLipschitzL0With` in `L⁰(μ)` for a nonnegative measurable
bound function `K : Ω → ℝ`. -/
theorem isLatticeLipschitzL0With_iff_le_mk_mul {K : Ω → ℝ} (hKm : Measurable K)
    (hK0 : ∀ ω, 0 ≤ K ω) {T : X → (Ω →ₘ[μ] ℝ)} :
    IsLatticeLipschitzL0With μ K T ↔
      ∀ f g : X, |T f - T g| ≤ AEEqFun.mk K hKm.aestronglyMeasurable *
        |KoetheFunctionSpace.toAEEqFun (μ := μ) f - KoetheFunctionSpace.toAEEqFun (μ := μ) g| := by
  let K_ae : Ω →ₘ[μ] ℝ := AEEqFun.mk K hKm.aestronglyMeasurable
  have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  have hK_ae_nn : 0 ≤ K_ae := AEEqFun.coeFn_le.mp (by
    filter_upwards [h0_ae, AEEqFun.coeFn_mk K hKm.aestronglyMeasurable] with ω h0 hmk
    rw [h0, Pi.zero_apply, hmk]; exact hK0 ω)
  rw [← isLatticeLipschitzL0With_max_zero_iff_le_mul μ hK_ae_nn, isLatticeLipschitzL0With_iff,
    isLatticeLipschitzL0With_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨fun _ ↦ le_max_right _ _, fun f g ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hK0, fun f g ↦ ?_⟩⟩
  · filter_upwards [h f g, AEEqFun.coeFn_mk K hKm.aestronglyMeasurable] with ω hω hmk
    rwa [hmk, max_eq_left (hK0 ω)]
  · filter_upwards [h f g, AEEqFun.coeFn_mk K hKm.aestronglyMeasurable] with ω hω hmk
    rwa [hmk, max_eq_left (hK0 ω)] at hω

end Definitions

section BetweenKoetheSpaces
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

/-- An operator `T : X → Y` between Köthe function spaces over `(Ω, μ)` is *lattice Lipschitz with
bound function* `K : Ω → ℝ` if `toAEEqFun ∘ T` satisfies `IsLatticeLipschitzL0With μ K`. -/
def IsLatticeLipschitzWith (K : Ω → ℝ) (T : X → Y) : Prop :=
  IsLatticeLipschitzL0With μ K (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T)
theorem isLatticeLipschitzWith_def (K : Ω → ℝ) (T : X → Y) :
    IsLatticeLipschitzWith μ K T =
      IsLatticeLipschitzL0With μ K (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) := by rfl
@[simp, grind =] theorem isLatticeLipschitzWith_iff_comp_toAEEqFun {K : Ω → ℝ} {T : X → Y} :
    IsLatticeLipschitzWith μ K T ↔
      IsLatticeLipschitzL0With μ K (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) := by rfl
theorem isLatticeLipschitzWith_iff {K : Ω → ℝ} {T : X → Y} :
    IsLatticeLipschitzWith μ K T ↔ (∀ ω, 0 ≤ K ω) ∧ ∀ f g : X, ∀ᵐ ω ∂μ,
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) ω -
          KoetheFunctionSpace.toAEEqFun (μ := μ) (T g) ω| ≤
        K ω * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω -
          KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| := by rfl

/-- An operator `T : X → Y` between Köthe function spaces over `(Ω, μ)` is *lattice Lipschitz* if
it satisfies `IsLatticeLipschitzWith μ K T` for some nonnegative `K : Ω → ℝ`. -/
def IsLatticeLipschitz (T : X → Y) : Prop :=
  ∃ K : Ω → ℝ, IsLatticeLipschitzWith μ K T
theorem isLatticeLipschitz_def (T : X → Y) :
    IsLatticeLipschitz μ T = ∃ K : Ω → ℝ, IsLatticeLipschitzWith μ K T := by rfl
@[simp, grind =] theorem isLatticeLipschitz_iff_comp_toAEEqFun {T : X → Y} :
    IsLatticeLipschitz μ T ↔
      IsLatticeLipschitzL0 μ (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) := by rfl

end BetweenKoetheSpaces

/-! ### 2. Indicator Commutation and Disjoint Additivity -/

section BasicProperties
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

private lemma ae_not_mem_inter_of_aeDisjoint {A B : Set Ω} (hAB : AEDisjoint μ A B) :
    ∀ᵐ ω ∂μ, ω ∉ A ∩ B := by
  rw [ae_iff, show {ω : Ω | ¬ ω ∉ A ∩ B} = A ∩ B by ext; simp]; exact hAB

private lemma indicator_eq_zero_of_measure_zero {A : Set Ω} (hA : MeasurableSet A) (hμA : μ A = 0)
    (f : X) : (KoetheFunctionSpace.indicator (μ := μ) hA) f = 0 := by
  apply KoetheFunctionSpace.ext_ae (μ := μ); rw [map_zero]
  have hnotA : ∀ᵐ ω ∂μ, ω ∉ A := by rw [ae_iff, show {ω : Ω | ¬ ω ∉ A} = A by ext; simp]; exact hμA
  have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  filter_upwards [KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hA f, h0_ae, hnotA]
    with ω h1 h0 hω
  simp [h1, h0, hω]

private lemma indicator_of_subset {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (f : X) :
    (KoetheFunctionSpace.indicator (μ := μ) hA) ((KoetheFunctionSpace.indicator (μ := μ) hB) f) =
      (KoetheFunctionSpace.indicator (μ := μ) hB) f := by
  apply KoetheFunctionSpace.ext_ae (μ := μ)
  filter_upwards [KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hA
      ((KoetheFunctionSpace.indicator (μ := μ) hB) f),
    KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hB f] with ω h1 h2
  rw [h1]; by_cases hωB : ω ∈ B
  · rw [Set.indicator_of_mem (hsub hωB)]
  · by_cases hωA : ω ∈ A <;> simp [hωA, hωB, h2]

/-- A lattice Lipschitz operator `T : X → L⁰(μ)` vanishing at `0` commutes `μ`-almost everywhere
with multiplication by measurable-set indicators. -/
theorem IsLatticeLipschitzL0.coeFn_apply_indicator_ae {T : X → (Ω →ₘ[μ] ℝ)}
    (hT : IsLatticeLipschitzL0 μ T) (hT0 : T 0 = 0) {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    (T ((KoetheFunctionSpace.indicator (μ := μ) hA) f) : Ω → ℝ) =ᵐ[μ] A.indicator (T f) := by
  obtain ⟨K, -, hK⟩ := hT
  have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  have hT0_ae : (T 0 : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := hT0 ▸ h0_ae
  have hf0_ae : (KoetheFunctionSpace.toAEEqFun (μ := μ) (0 : X) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) :=
    (map_zero (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X))) ▸ h0_ae
  filter_upwards [hK f ((KoetheFunctionSpace.indicator (μ := μ) hA) f),
    hK ((KoetheFunctionSpace.indicator (μ := μ) hA) f) 0,
    KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hA f, hT0_ae, hf0_ae]
    with ω h1 h2 hind hT0ω hf0ω
  by_cases hωA : ω ∈ A
  · rw [hind, Set.indicator_of_mem hωA, sub_self, abs_zero, mul_zero] at h1
    rw [Set.indicator_of_mem hωA, sub_eq_zero.mp (abs_nonpos_iff.mp h1)]
  · rw [hind, Set.indicator_of_notMem hωA, hT0ω, hf0ω, Pi.zero_apply, sub_zero, sub_zero,
      abs_zero, mul_zero] at h2
    rw [Set.indicator_of_notMem hωA, abs_nonpos_iff.mp h2]

/-- A lattice Lipschitz operator `T : X → L⁰(μ)` vanishing at `0` is additive across indicator
truncations onto `μ`-almost-disjoint measurable sets. -/
theorem IsLatticeLipschitzL0.apply_indicator_add_indicator_of_ae_disjoint {T : X → (Ω →ₘ[μ] ℝ)}
    (hT : IsLatticeLipschitzL0 μ T) (hT0 : T 0 = 0) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : AEDisjoint μ A B) (f g : X) :
    T ((KoetheFunctionSpace.indicator (μ := μ) hA) f +
        (KoetheFunctionSpace.indicator (μ := μ) hB) g) =
      T ((KoetheFunctionSpace.indicator (μ := μ) hA) f) +
        T ((KoetheFunctionSpace.indicator (μ := μ) hB) g) := by
  let u : X := (KoetheFunctionSpace.indicator (μ := μ) hA) f +
    (KoetheFunctionSpace.indicator (μ := μ) hB) g
  have huA : (KoetheFunctionSpace.indicator (μ := μ) hA) u =
      (KoetheFunctionSpace.indicator (μ := μ) hA) f := by
    rw [map_add, indicator_of_subset hA hA Subset.rfl f, KoetheFunctionSpace.indicator_indicator,
      indicator_eq_zero_of_measure_zero (hA.inter hB) hAB g, add_zero]
  have huB : (KoetheFunctionSpace.indicator (μ := μ) hB) u =
      (KoetheFunctionSpace.indicator (μ := μ) hB) g := by
    rw [map_add, KoetheFunctionSpace.indicator_indicator,
      indicator_eq_zero_of_measure_zero (hB.inter hA) (Set.inter_comm B A ▸ hAB) f, zero_add,
      indicator_of_subset hB hB Subset.rfl g]
  have huAB : (KoetheFunctionSpace.indicator (μ := μ) (hA.union hB)) u = u := by
    rw [KoetheFunctionSpace.indicator_union_of_ae_disjoint hA hB hAB u, huA, huB]
  change T u = _; rw [← huAB, ← huA, ← huB]; apply AEEqFun.ext
  filter_upwards [hT.coeFn_apply_indicator_ae hT0 (hA.union hB) u,
    hT.coeFn_apply_indicator_ae hT0 hA u, hT.coeFn_apply_indicator_ae hT0 hB u,
    AEEqFun.coeFn_add (T ((KoetheFunctionSpace.indicator (μ := μ) hA) u))
      (T ((KoetheFunctionSpace.indicator (μ := μ) hB) u)),
    ae_not_mem_inter_of_aeDisjoint hAB] with ω huω hAω hBω haddω hnotAB
  rw [huω, haddω, Pi.add_apply, hAω, hBω]
  by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B
  · exact (hnotAB ⟨hωA, hωB⟩).elim
  all_goals simp [hωA, hωB]

/-- A lattice Lipschitz operator `T : X → L⁰(μ)` vanishing at `0` is additive across indicator
truncations onto disjoint measurable sets. -/
theorem IsLatticeLipschitzL0.apply_indicator_add_indicator_of_disjoint {T : X → (Ω →ₘ[μ] ℝ)}
    (hT : IsLatticeLipschitzL0 μ T) (hT0 : T 0 = 0) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) (f g : X) :
    T ((KoetheFunctionSpace.indicator (μ := μ) hA) f +
        (KoetheFunctionSpace.indicator (μ := μ) hB) g) =
      T ((KoetheFunctionSpace.indicator (μ := μ) hA) f) +
        T ((KoetheFunctionSpace.indicator (μ := μ) hB) g) :=
  hT.apply_indicator_add_indicator_of_ae_disjoint hT0 hA hB hAB.aedisjoint f g

private lemma apply_sum_indicator_of_disjoint {ι : Type*} {T : X → (Ω →ₘ[μ] ℝ)}
    (hT : IsLatticeLipschitzL0 μ T) (hT0 : T 0 = 0) (D : Finset ι) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : (D : Set ι).PairwiseDisjoint A) (u : ι → X) :
    T (∑ i ∈ D, (KoetheFunctionSpace.indicator (μ := μ) (hA i)) (u i)) =
      ∑ i ∈ D, T ((KoetheFunctionSpace.indicator (μ := μ) (hA i)) (u i)) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [hT0]
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hU : MeasurableSet (⋃ i ∈ s, A i) := s.measurableSet_biUnion fun i _ ↦ hA i
    have hdisj_aU : Disjoint (A a) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (by rintro rfl; exact ha hi)
    let v : X := ∑ i ∈ s, (KoetheFunctionSpace.indicator (μ := μ) (hA i)) (u i)
    have hvU : (KoetheFunctionSpace.indicator (μ := μ) hU) v = v :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun i hi ↦
        indicator_of_subset hU (hA i) (Set.subset_biUnion_of_mem hi) (u i))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change T ((KoetheFunctionSpace.indicator (μ := μ) (hA a)) (u a) + v) = _
    rw [← hvU, hT.apply_indicator_add_indicator_of_disjoint hT0 (hA a) hU hdisj_aU (u a) v,
      hvU, ih hdisj_s]

section TargetKoethe
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

/-- A lattice Lipschitz operator `T : X → Y` vanishing at `0` commutes with measurable-set
indicator projections. -/
theorem IsLatticeLipschitz.apply_indicator {T : X → Y} (hT : IsLatticeLipschitz μ T)
    (hT0 : T 0 = 0) {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    T ((KoetheFunctionSpace.indicator (μ := μ) hA) f) =
      (KoetheFunctionSpace.indicator (μ := μ) hA) (T f) := by
  have hT' : IsLatticeLipschitzL0 μ (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) := hT
  have hT0' : (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) 0 = 0 := by simp [hT0]
  exact KoetheFunctionSpace.ext_ae ((hT'.coeFn_apply_indicator_ae hT0' hA f).trans
    (KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hA (T f)).symm)

/-- A lattice Lipschitz operator `T : X → Y` vanishing at `0` is additive across indicator
truncations onto `μ`-almost-disjoint measurable sets. -/
theorem IsLatticeLipschitz.apply_indicator_add_indicator_of_ae_disjoint {T : X → Y}
    (hT : IsLatticeLipschitz μ T) (hT0 : T 0 = 0) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : AEDisjoint μ A B) (f g : X) :
    T ((KoetheFunctionSpace.indicator (μ := μ) hA) f +
        (KoetheFunctionSpace.indicator (μ := μ) hB) g) =
      T ((KoetheFunctionSpace.indicator (μ := μ) hA) f) +
        T ((KoetheFunctionSpace.indicator (μ := μ) hB) g) := by
  have hT' : IsLatticeLipschitzL0 μ (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) := hT
  have hT0' : (KoetheFunctionSpace.toAEEqFun (μ := μ) ∘ T) 0 = 0 := by simp [hT0]
  apply KoetheFunctionSpace.ext (μ := μ); rw [map_add]
  exact hT'.apply_indicator_add_indicator_of_ae_disjoint hT0' hA hB hAB f g

/-- A lattice Lipschitz operator `T : X → Y` vanishing at `0` is additive across indicator
truncations onto disjoint measurable sets. -/
theorem IsLatticeLipschitz.apply_indicator_add_indicator_of_disjoint {T : X → Y}
    (hT : IsLatticeLipschitz μ T) (hT0 : T 0 = 0) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) (f g : X) :
    T ((KoetheFunctionSpace.indicator (μ := μ) hA) f +
        (KoetheFunctionSpace.indicator (μ := μ) hB) g) =
      T ((KoetheFunctionSpace.indicator (μ := μ) hA) f) +
        T ((KoetheFunctionSpace.indicator (μ := μ) hB) g) :=
  hT.apply_indicator_add_indicator_of_ae_disjoint hT0 hA hB hAB.aedisjoint f g

end TargetKoethe
end BasicProperties

/-! ### 3. Constant Nonlinear Superposition Operator `f ↦ 1 / (1 + |f|)` -/

section InvOneAddAbs
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

private lemma aestronglyMeasurable_invOneAddAbs (f : X) :
    AEStronglyMeasurable (fun ω ↦ 1 / (1 + |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|)) μ :=
  (measurable_const.div (measurable_const.add (continuous_abs.measurable.comp
    (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable))).aestronglyMeasurable

private abbrev invOneAddAbsAEEqFun (f : X) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (fun ω ↦ 1 / (1 + |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|))
    (aestronglyMeasurable_invOneAddAbs μ X f)

variable [IsBanachFunctionSpace μ X]

private lemma invOneAddAbsAEEqFun_abs_le (f : X) :
    |invOneAddAbsAEEqFun μ X f| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.constOne μ X)| := by
  rw [KoetheFunctionSpace.toAEEqFun_constOne, ← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (invOneAddAbsAEEqFun μ X f),
    AEEqFun.coeFn_mk (fun ω ↦ 1 / (1 + |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|))
      (aestronglyMeasurable_invOneAddAbs μ X f),
    AEEqFun.coeFn_abs (AEEqFun.const Ω (1 : ℝ)), AEEqFun.coeFn_const Ω (1 : ℝ)]
    with ω habs₁ hmk habs₂ hc
  rw [habs₁, hmk, habs₂, hc, Function.const_apply, abs_one, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

/-- The nonlinear superposition operator `f ↦ (ω ↦ 1 / (1 + |f ω|))` on a Banach function space
`X` over `(Ω, μ)`. -/
def invOneAddAbsOp (f : X) : X := KoetheFunctionSpace.ofAbsLe (invOneAddAbsAEEqFun_abs_le μ X f)

/-- Pointwise `μ`-almost-everywhere evaluation of `invOneAddAbsOp μ X f`. -/
theorem coeFn_toAEEqFun_invOneAddAbsOp (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (invOneAddAbsOp μ X f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ 1 / (1 + |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|) := by
  change (KoetheFunctionSpace.toAEEqFun (μ := μ)
    (KoetheFunctionSpace.ofAbsLe (invOneAddAbsAEEqFun_abs_le μ X f)) : Ω → ℝ) =ᵐ[μ] _
  rw [KoetheFunctionSpace.toAEEqFun_ofAbsLe]; exact AEEqFun.coeFn_mk _ _

/-- Evaluating `invOneAddAbsOp μ X` at `0` yields the order unit `constOne μ X`. -/
@[simp, grind =] theorem invOneAddAbsOp_zero :
    invOneAddAbsOp μ X 0 = KoetheFunctionSpace.constOne μ X := by
  apply KoetheFunctionSpace.ext_ae (μ := μ); rw [KoetheFunctionSpace.toAEEqFun_constOne]
  have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  have hf0 : (KoetheFunctionSpace.toAEEqFun (μ := μ) (0 : X) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) :=
    (map_zero (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X))) ▸ h0_ae
  filter_upwards [coeFn_toAEEqFun_invOneAddAbsOp μ X 0, hf0, AEEqFun.coeFn_const Ω (1 : ℝ)]
    with ω hω hf0ω hc
  rw [hω, hf0ω, hc]; simp

/-- The operator `invOneAddAbsOp μ X` is lattice Lipschitz with constant bound `1`. -/
theorem isLatticeLipschitzWith_one_invOneAddAbsOp :
    IsLatticeLipschitzWith μ 1 (invOneAddAbsOp μ X) := by
  rw [isLatticeLipschitzWith_iff]; refine ⟨fun _ ↦ zero_le_one, fun f g ↦ ?_⟩
  filter_upwards [coeFn_toAEEqFun_invOneAddAbsOp μ X f, coeFn_toAEEqFun_invOneAddAbsOp μ X g]
    with ω hfω hgω
  rw [hfω, hgω, Pi.one_apply, one_mul]
  set a := KoetheFunctionSpace.toAEEqFun (μ := μ) f ω
  set b := KoetheFunctionSpace.toAEEqFun (μ := μ) g ω
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  have hprod : 1 ≤ (1 + |a|) * (1 + |b|) := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (abs_nonneg a)) (le_add_of_nonneg_right (abs_nonneg b))
  rw [div_sub_div 1 1 ha.ne' hb.ne', one_mul, mul_one,
    show 1 + |b| - (1 + |a|) = |b| - |a| by ring, abs_div, abs_of_pos (mul_pos ha hb)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hprod).trans
    ((div_one _).trans_le (abs_sub_comm |b| |a| ▸ abs_abs_sub_abs_le a b))

/-- The operator `invOneAddAbsOp μ X` is lattice Lipschitz on `X`. -/
theorem isLatticeLipschitz_invOneAddAbsOp : IsLatticeLipschitz μ (invOneAddAbsOp μ X) :=
  ⟨1, isLatticeLipschitzWith_one_invOneAddAbsOp μ X⟩

end InvOneAddAbs

/-! ### 4. Simple-Function and Pointwise `LipZero` Superposition Operators -/

section Superposition
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma lipZero_continuous (φ : OptimalTransport.LipZero ℝ 0) : Continuous φ :=
  (OptimalTransport.LipZero.lipschitzWith_lipschitzConst φ).continuous

private lemma lipZero_abs_sub_le (φ : OptimalTransport.LipZero ℝ 0) (x y : ℝ) :
    |φ x - φ y| ≤ ‖φ‖ * |x - y| := by
  simpa only [OptimalTransport.LipZero.norm_def, Real.dist_eq] using
    OptimalTransport.LipZero.abs_sub_le_lipschitzConst_mul_dist φ x y

private lemma lipZero_abs_apply_le (φ : OptimalTransport.LipZero ℝ 0) (x : ℝ) :
    |φ x| ≤ ‖φ‖ * |x| := by
  simpa only [OptimalTransport.LipZero.norm_def, Real.dist_eq, sub_zero] using
    OptimalTransport.LipZero.abs_apply_le_lipschitzConst_mul_dist φ x

/-- For any simple function `ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)`, the pointwise
Lipschitz-norm profile `ω ↦ ‖ψ ω‖` belongs to `L^∞(μ)`. -/
theorem memLp_top_norm_simpleFunc (μ : Measure Ω)
    (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)) : MemLp (fun ω ↦ ‖ψ ω‖) ∞ μ :=
  memLp_top_of_bound (ψ.map norm).aestronglyMeasurable (∑ φ ∈ ψ.range, ‖φ‖)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact Finset.single_le_sum (fun φ _ ↦ norm_nonneg φ) (ψ.mem_range_self ω))

section SimpleSuperposition
variable (μ : Measure Ω)
  (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

private lemma measurable_simpleFunc_lipZero_eval
    (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)) {g : Ω → ℝ} (hg : Measurable g) :
    Measurable fun ω ↦ ψ ω (g ω) := by
  have heq : (fun ω ↦ ψ ω (g ω)) =
      fun ω ↦ ∑ φ ∈ ψ.range, (ψ ⁻¹' {φ}).indicator (fun ω' ↦ φ (g ω')) ω := by
    funext ω; rw [Finset.sum_eq_single (ψ ω)]
    · simp
    · intro φ _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
    · intro hnot; exact (hnot (ψ.mem_range_self ω)).elim
  rw [heq]; exact Finset.measurable_sum ψ.range fun φ _ ↦
    ((lipZero_continuous φ).measurable.comp hg).indicator (ψ.measurableSet_fiber φ)

private abbrev simpleSuperpositionAEEqFun (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0))
    (f : X) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (fun ω ↦ ψ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω))
    (measurable_simpleFunc_lipZero_eval ψ
      (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable).aestronglyMeasurable

private lemma simpleSuperpositionAEEqFun_abs_le
    (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)) (f : X) :
    |simpleSuperpositionAEEqFun μ X ψ f| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) ((∑ φ ∈ ψ.range, ‖φ‖) • f)| := by
  set C : ℝ := ∑ φ ∈ ψ.range, ‖φ‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun φ _ ↦ norm_nonneg φ
  rw [map_smul, ← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (simpleSuperpositionAEEqFun μ X ψ f),
    AEEqFun.coeFn_mk (fun ω ↦ ψ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω))
      (measurable_simpleFunc_lipZero_eval ψ
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable).aestronglyMeasurable,
    AEEqFun.coeFn_abs (C • KoetheFunctionSpace.toAEEqFun (μ := μ) f),
    AEEqFun.coeFn_smul C (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω ha₁ hmk ha₂ hsm
  rw [ha₁, hmk, ha₂, hsm, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC0]
  exact (lipZero_abs_apply_le (ψ ω) _).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun φ _ ↦ norm_nonneg φ) (ψ.mem_range_self ω)) (abs_nonneg _))

/-- The superposition operator `f ↦ (ω ↦ ψ ω (f ω))` on a Köthe function space `X` associated to a
`LipZero ℝ 0`-valued simple function `ψ`. -/
def simpleSuperpositionOp (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)) (f : X) : X :=
  KoetheFunctionSpace.ofAbsLe (simpleSuperpositionAEEqFun_abs_le μ X ψ f)

/-- Pointwise `μ`-almost-everywhere evaluation of `simpleSuperpositionOp μ X ψ f`. -/
theorem coeFn_toAEEqFun_simpleSuperpositionOp (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0))
    (f : X) : (KoetheFunctionSpace.toAEEqFun (μ := μ) (simpleSuperpositionOp μ X ψ f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ψ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := by
  change (KoetheFunctionSpace.toAEEqFun (μ := μ)
    (KoetheFunctionSpace.ofAbsLe (simpleSuperpositionAEEqFun_abs_le μ X ψ f)) : Ω → ℝ) =ᵐ[μ] _
  rw [KoetheFunctionSpace.toAEEqFun_ofAbsLe]; exact AEEqFun.coeFn_mk _ _

/-- `simpleSuperpositionOp μ X ψ` vanishes at `0`. -/
@[simp, grind =] theorem simpleSuperpositionOp_zero
    (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)) : simpleSuperpositionOp μ X ψ 0 = 0 := by
  apply KoetheFunctionSpace.ext_ae (μ := μ)
  have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  have hf0 : (KoetheFunctionSpace.toAEEqFun (μ := μ) (0 : X) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) :=
    (map_zero (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X))) ▸ h0_ae
  filter_upwards [coeFn_toAEEqFun_simpleSuperpositionOp μ X ψ 0, hf0] with ω hω h0ω
  rw [hω, h0ω, Pi.zero_apply, OptimalTransport.LipZero.apply_basepoint]

/-- Every `LipZero ℝ 0`-valued simple function `ψ` induces a lattice Lipschitz operator on `X`
with bound function `ω ↦ ‖ψ ω‖`. -/
theorem isLatticeLipschitzWith_simpleSuperpositionOp
    (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)) :
    IsLatticeLipschitzWith μ (fun ω ↦ ‖ψ ω‖) (simpleSuperpositionOp μ X ψ) := by
  rw [isLatticeLipschitzWith_iff]; refine ⟨fun ω ↦ norm_nonneg (ψ ω), fun f g ↦ ?_⟩
  filter_upwards [coeFn_toAEEqFun_simpleSuperpositionOp μ X ψ f,
    coeFn_toAEEqFun_simpleSuperpositionOp μ X ψ g] with ω hfω hgω
  rw [hfω, hgω]; exact lipZero_abs_sub_le (ψ ω) _ _

/-- Every `LipZero ℝ 0`-valued simple function `ψ` induces a lattice Lipschitz operator on `X`. -/
theorem isLatticeLipschitz_simpleSuperpositionOp
    (ψ : SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)) :
    IsLatticeLipschitz μ (simpleSuperpositionOp μ X ψ) :=
  ⟨fun ω ↦ ‖ψ ω‖, isLatticeLipschitzWith_simpleSuperpositionOp μ X ψ⟩

end SimpleSuperposition

private def approxRealSimpleFunc (g : Ω → ℝ) (n : ℕ) : SimpleFunc Ω ℝ :=
  (SimpleFunc.eapprox (fun ω ↦ ENNReal.ofReal (max (g ω) 0)) n).map ENNReal.toReal -
    (SimpleFunc.eapprox (fun ω ↦ ENNReal.ofReal (max (-g ω) 0)) n).map ENNReal.toReal

private lemma tendsto_approxRealSimpleFunc {g : Ω → ℝ} (hg : Measurable g) (ω : Ω) :
    Tendsto (fun n ↦ approxRealSimpleFunc g n ω) atTop (nhds (g ω)) := by
  have hp : Measurable fun ω' ↦ ENNReal.ofReal (max (g ω') 0) :=
    (hg.max measurable_const).ennreal_ofReal
  have hn : Measurable fun ω' ↦ ENNReal.ofReal (max (-g ω') 0) :=
    (hg.neg.max measurable_const).ennreal_ofReal
  have h1 : Tendsto (fun n ↦
      ((SimpleFunc.eapprox (fun ω' ↦ ENNReal.ofReal (max (g ω') 0)) n).map ENNReal.toReal) ω)
      atTop (nhds (max (g ω) 0)) := by
    simpa only [SimpleFunc.map_apply, Function.comp_def,
      ENNReal.toReal_ofReal (le_max_right (g ω) 0)] using
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
        (SimpleFunc.tendsto_eapprox hp ω)
  have h2 : Tendsto (fun n ↦
      ((SimpleFunc.eapprox (fun ω' ↦ ENNReal.ofReal (max (-g ω') 0)) n).map ENNReal.toReal) ω)
      atTop (nhds (max (-g ω) 0)) := by
    simpa only [SimpleFunc.map_apply, Function.comp_def,
      ENNReal.toReal_ofReal (le_max_right (-g ω) 0)] using
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
        (SimpleFunc.tendsto_eapprox hn ω)
  have hdiff : max (g ω) 0 - max (-g ω) 0 = g ω := by
    rcases le_total 0 (g ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  exact hdiff ▸ (h1.sub h2)

section PointwiseSuperposition
variable (μ : Measure Ω)
  (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

private lemma aestronglyMeasurable_lipZero_comp {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : ∀ x : ℝ, AEMeasurable (fun ω ↦ Φ ω x) μ) {g : Ω → ℝ} (hg : Measurable g) :
    AEStronglyMeasurable (fun ω ↦ Φ ω (g ω)) μ := by
  have hsimple (s : SimpleFunc Ω ℝ) : AEStronglyMeasurable (fun ω ↦ Φ ω (s ω)) μ := by
    have heq : (fun ω ↦ Φ ω (s ω)) =
        fun ω ↦ ∑ r ∈ s.range, (s ⁻¹' {r}).indicator (fun ω' ↦ Φ ω' r) ω := by
      funext ω; rw [Finset.sum_eq_single (s ω)]
      · simp
      · intro r _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
      · intro hnot; exact (hnot (s.mem_range_self ω)).elim
    rw [heq]; exact Finset.aestronglyMeasurable_fun_sum s.range fun r _ ↦
      (hΦ r).aestronglyMeasurable.indicator (s.measurableSet_fiber r)
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hsimple (approxRealSimpleFunc g n))
    (Eventually.of_forall fun ω ↦
      ((lipZero_continuous (Φ ω)).tendsto (g ω)).comp (tendsto_approxRealSimpleFunc hg ω))

/-- Pointwise superposition operator `X → L⁰(μ)` sending `f : X` to the `μ`-a.e. class of
`ω ↦ Φ ω (toAEEqFun f ω)` for any `Φ : Ω → OptimalTransport.LipZero ℝ 0` with `μ`-a.e. measurable
scalar evaluations. -/
def superpositionL0 (Φ : Ω → OptimalTransport.LipZero ℝ 0)
    (hΦ : ∀ x : ℝ, AEMeasurable (fun ω ↦ Φ ω x) μ) (f : X) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω))
    (aestronglyMeasurable_lipZero_comp μ hΦ (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable)

/-- Pointwise `μ`-almost-everywhere evaluation of `superpositionL0 μ X Φ hΦ f`. -/
theorem coeFn_superpositionL0 (Φ : Ω → OptimalTransport.LipZero ℝ 0)
    (hΦ : ∀ x : ℝ, AEMeasurable (fun ω ↦ Φ ω x) μ) (f : X) :
    (superpositionL0 μ X Φ hΦ f : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := AEEqFun.coeFn_mk _ _

/-- `superpositionL0 μ X Φ hΦ` maps `0` to `0`. -/
@[simp, grind =] theorem superpositionL0_zero (Φ : Ω → OptimalTransport.LipZero ℝ 0)
    (hΦ : ∀ x : ℝ, AEMeasurable (fun ω ↦ Φ ω x) μ) : superpositionL0 μ X Φ hΦ 0 = 0 := by
  apply AEEqFun.ext
  have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  have hf0 : (KoetheFunctionSpace.toAEEqFun (μ := μ) (0 : X) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) :=
    (map_zero (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X))) ▸ h0_ae
  filter_upwards [coeFn_superpositionL0 μ X Φ hΦ 0, hf0, h0_ae] with ω hω hf0ω h0ω
  rw [hω, hf0ω, h0ω, Pi.zero_apply, OptimalTransport.LipZero.apply_basepoint]

/-- `superpositionL0 μ X Φ hΦ` is lattice Lipschitz into `L⁰(μ)` with bound `ω ↦ ‖Φ ω‖`. -/
theorem isLatticeLipschitzL0With_superpositionL0 (Φ : Ω → OptimalTransport.LipZero ℝ 0)
    (hΦ : ∀ x : ℝ, AEMeasurable (fun ω ↦ Φ ω x) μ) :
    IsLatticeLipschitzL0With μ (fun ω ↦ ‖Φ ω‖) (superpositionL0 μ X Φ hΦ) := by
  rw [isLatticeLipschitzL0With_iff]; refine ⟨fun ω ↦ norm_nonneg (Φ ω), fun f g ↦ ?_⟩
  filter_upwards [coeFn_superpositionL0 μ X Φ hΦ f, coeFn_superpositionL0 μ X Φ hΦ g]
    with ω hfω hgω
  rw [hfω, hgω]; exact lipZero_abs_sub_le (Φ ω) _ _

/-- `superpositionL0 μ X Φ hΦ` is lattice Lipschitz into `L⁰(μ)`. -/
theorem isLatticeLipschitzL0_superpositionL0 (Φ : Ω → OptimalTransport.LipZero ℝ 0)
    (hΦ : ∀ x : ℝ, AEMeasurable (fun ω ↦ Φ ω x) μ) :
    IsLatticeLipschitzL0 μ (superpositionL0 μ X Φ hΦ) :=
  ⟨fun ω ↦ ‖Φ ω‖, isLatticeLipschitzL0With_superpositionL0 μ X Φ hΦ⟩

private lemma unitSuperposition_abs_le {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : ∀ x : ℝ, AEMeasurable (fun ω ↦ Φ ω x) μ) (hΦ1 : ∀ ω, ‖Φ ω‖ ≤ 1) (f : X) :
    |superpositionL0 μ X Φ hΦ f| ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) f| := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (superpositionL0 μ X Φ hΦ f), coeFn_superpositionL0 μ X Φ hΦ f,
    AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω ha₁ hsup ha₂
  rw [ha₁, hsup, ha₂]; exact (lipZero_abs_apply_le _ _).trans
    ((mul_le_mul_of_nonneg_right (hΦ1 ω) (abs_nonneg _)).trans_eq (one_mul _))

variable {μ} in
/-- Every `μ`-a.e. weakly measurable map `Φ : Ω → OptimalTransport.LipZero ℝ 0` has `μ`-a.e.
measurable scalar evaluations `ω ↦ Φ ω x`. -/
theorem aemeasurable_eval_of_ae_weaklyMeasurable {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : ∀ ℓ : StrongDual ℝ (OptimalTransport.LipZero ℝ 0), AEMeasurable (ℓ ∘ Φ) μ) (x : ℝ) :
    AEMeasurable (fun ω ↦ Φ ω x) μ := by
  simpa only [Function.comp_def, OptimalTransport.toLipZeroDual_molecule] using
    hΦ (OptimalTransport.toLipZeroDual ℝ 0 (OptimalTransport.ArensEellsSpace.molecule 0 x))

variable {μ} in
/-- Every weakly measurable map `Φ : Ω → OptimalTransport.LipZero ℝ 0` has `μ`-a.e. measurable
scalar evaluations `ω ↦ Φ ω x`. -/
theorem aemeasurable_eval_of_weaklyMeasurable {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : ∀ ℓ : StrongDual ℝ (OptimalTransport.LipZero ℝ 0), Measurable (ℓ ∘ Φ)) (x : ℝ) :
    AEMeasurable (fun ω ↦ Φ ω x) μ :=
  aemeasurable_eval_of_ae_weaklyMeasurable (fun ℓ ↦ (hΦ ℓ).aemeasurable) x

variable {μ} in
/-- Every `μ`-a.e. strongly measurable map `Φ : Ω → OptimalTransport.LipZero ℝ 0` has `μ`-a.e.
measurable scalar evaluations `ω ↦ Φ ω x`. -/
theorem aemeasurable_eval_of_aestronglyMeasurable {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : AEStronglyMeasurable Φ μ) (x : ℝ) : AEMeasurable (fun ω ↦ Φ ω x) μ :=
  aemeasurable_eval_of_ae_weaklyMeasurable
    (fun ℓ ↦ (ℓ.continuous.comp_aestronglyMeasurable hΦ).aemeasurable) x

/-- Every `μ`-a.e. strongly measurable map `Φ : Ω → OptimalTransport.LipZero ℝ 0` defines a
well-defined lattice Lipschitz superposition operator `X → (Ω →ₘ[μ] ℝ)`. -/
theorem isLatticeLipschitzL0_superpositionL0_of_aestronglyMeasurable
    {Φ : Ω → OptimalTransport.LipZero ℝ 0} (hΦ : AEStronglyMeasurable Φ μ) :
    IsLatticeLipschitzL0 μ (superpositionL0 μ X Φ (aemeasurable_eval_of_aestronglyMeasurable hΦ)) :=
  isLatticeLipschitzL0_superpositionL0 μ X Φ (aemeasurable_eval_of_aestronglyMeasurable hΦ)

/-- Every strongly measurable map `Φ : Ω → OptimalTransport.LipZero ℝ 0` defines a well-defined
lattice Lipschitz superposition operator `X → (Ω →ₘ[μ] ℝ)`. -/
theorem isLatticeLipschitzL0_superpositionL0_of_stronglyMeasurable
    {Φ : Ω → OptimalTransport.LipZero ℝ 0} (hΦ : StronglyMeasurable Φ) :
    IsLatticeLipschitzL0 μ
      (superpositionL0 μ X Φ (aemeasurable_eval_of_aestronglyMeasurable hΦ.aestronglyMeasurable)) :=
  isLatticeLipschitzL0_superpositionL0_of_aestronglyMeasurable μ X hΦ.aestronglyMeasurable

/-- Every `μ`-a.e. weakly measurable map `Φ : Ω → OptimalTransport.LipZero ℝ 0` defines a
well-defined lattice Lipschitz superposition operator `X → (Ω →ₘ[μ] ℝ)`. -/
theorem isLatticeLipschitzL0_superpositionL0_of_ae_weaklyMeasurable
    {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : ∀ ℓ : StrongDual ℝ (OptimalTransport.LipZero ℝ 0), AEMeasurable (ℓ ∘ Φ) μ) :
    IsLatticeLipschitzL0 μ (superpositionL0 μ X Φ (aemeasurable_eval_of_ae_weaklyMeasurable hΦ)) :=
  isLatticeLipschitzL0_superpositionL0 μ X Φ (aemeasurable_eval_of_ae_weaklyMeasurable hΦ)

/-- Every weakly measurable map `Φ : Ω → OptimalTransport.LipZero ℝ 0` defines a well-defined
lattice Lipschitz superposition operator `X → (Ω →ₘ[μ] ℝ)`. -/
theorem isLatticeLipschitzL0_superpositionL0_of_weaklyMeasurable
    {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : ∀ ℓ : StrongDual ℝ (OptimalTransport.LipZero ℝ 0), Measurable (ℓ ∘ Φ)) :
    IsLatticeLipschitzL0 μ (superpositionL0 μ X Φ (aemeasurable_eval_of_weaklyMeasurable hΦ)) :=
  isLatticeLipschitzL0_superpositionL0 μ X Φ (aemeasurable_eval_of_weaklyMeasurable hΦ)

end PointwiseSuperposition
end Superposition

/-! ### 5. Lipschitz Kernel Selection, Erratum Disproof, and Repaired Representation -/

section Representation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]

private lemma exists_rat_seq_tendsto (r : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun n ↦ (q n : ℝ)) atTop (nhds r) := by
  have hmem : r ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
    rw [(Rat.denseRange_cast (𝕜 := ℝ)).closure_eq]; exact Set.mem_univ r
  have hseq (n : ℕ) : ∃ q : ℚ, dist (q : ℝ) r < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨q, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨q, by simpa only [dist_comm] using hd⟩
  choose q hq using hseq
  refine ⟨q, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hq n).trans_le ((one_div_le_one_div_of_le (by positivity) ?_).trans hN.le)⟩
  exact_mod_cast Nat.succ_le_succ hn

/-- Every lattice Lipschitz operator `T : X → (Ω →ₘ[μ] ℝ)` with bound `K` on a Banach function
space `X` admits a kernel `Φ : Ω → ℝ → ℝ` with measurable scalar sections representing
`T (const μ X r)` `μ`-almost everywhere and `K ω`-Lipschitz fibers `Φ ω` (vanishing at `0`
everywhere when `T 0 = 0`). -/
theorem exists_lipschitz_rep_of_isLatticeLipschitzL0With {K : Ω → ℝ} {T : X → (Ω →ₘ[μ] ℝ)}
    (hT : IsLatticeLipschitzL0With μ K T) :
    ∃ Φ : Ω → ℝ → ℝ, (∀ r : ℝ, Measurable fun ω ↦ Φ ω r) ∧
      (∀ r : ℝ, (T (KoetheFunctionSpace.const μ X r) : Ω → ℝ) =ᵐ[μ] fun ω ↦ Φ ω r) ∧
      (∀ ω : Ω, LipschitzWith (Real.toNNReal (K ω)) (Φ ω)) ∧ (T 0 = 0 → ∀ ω : Ω, Φ ω 0 = 0) := by
  classical
  let g₀ : ℚ → Ω → ℝ := fun q ↦ T (KoetheFunctionSpace.const μ X (q : ℝ))
  have hpq_ae (p q : ℚ) : ∀ᵐ ω ∂μ, |g₀ p ω - g₀ q ω| ≤ K ω * |(p : ℝ) - (q : ℝ)| := by
    have hp := (KoetheFunctionSpace.toAEEqFun_const (μ := μ) (X := X) (p : ℝ)) ▸
      AEEqFun.coeFn_const Ω (p : ℝ)
    have hq := (KoetheFunctionSpace.toAEEqFun_const (μ := μ) (X := X) (q : ℝ)) ▸
      AEEqFun.coeFn_const Ω (q : ℝ)
    filter_upwards [hT.2 (KoetheFunctionSpace.const μ X (p : ℝ))
      (KoetheFunctionSpace.const μ X (q : ℝ)), hp, hq] with ω hω hpω hqω
    simpa only [hpω, hqω, Function.const_apply] using hω
  let E₀ : Set Ω := if T 0 = 0 then {ω | g₀ 0 ω ≠ 0} else ∅
  have hE₀ : μ E₀ = 0 := by
    dsimp only [E₀]; split_ifs with h0
    · have hg0 : g₀ 0 =ᵐ[μ] (0 : Ω → ℝ) := by
        simpa only [g₀, Rat.cast_zero, KoetheFunctionSpace.const_zero, h0] using
          (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)
      exact ae_iff.mp hg0
    · exact measure_empty
  let E : Set Ω :=
    E₀ ∪ ⋃ p : ℚ, ⋃ q : ℚ, {ω | ¬ |g₀ p ω - g₀ q ω| ≤ K ω * |(p : ℝ) - (q : ℝ)|}
  have hE : μ E = 0 := measure_union_null hE₀
    (measure_iUnion_null fun p ↦ measure_iUnion_null fun q ↦ ae_iff.mp (hpq_ae p q))
  obtain ⟨N, hEN, hNm, hμN⟩ := exists_measurable_superset_of_null hE
  let Ψ : ℚ → Ω → ℝ := fun q ↦ Nᶜ.indicator (g₀ q)
  have hΨ_meas (q : ℚ) : Measurable (Ψ q) := (T _).measurable.indicator hNm.compl
  have hΨ_ae (q : ℚ) : g₀ q =ᵐ[μ] Ψ q := by
    have hnotN : ∀ᵐ ω ∂μ, ω ∉ N := by
      rw [ae_iff, show {ω : Ω | ¬ ω ∉ N} = N by ext; simp]; exact hμN
    filter_upwards [hnotN] with ω hω; exact (Set.indicator_of_mem (Set.mem_compl hω) (g₀ q)).symm
  have hΨ_lip (ω : Ω) (p q : ℚ) : |Ψ p ω - Ψ q ω| ≤ K ω * |(p : ℝ) - (q : ℝ)| := by
    by_cases hωN : ω ∈ N
    · simp only [Ψ, Set.mem_compl_iff, not_not.mpr hωN, not_false_eq_true, Set.indicator_of_notMem,
        sub_self, abs_zero]
      exact mul_nonneg (hT.1 ω) (abs_nonneg _)
    · have hpq : |g₀ p ω - g₀ q ω| ≤ K ω * |(p : ℝ) - (q : ℝ)| := by
        by_contra hneg
        exact hωN (hEN (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, hneg⟩⟩)))
      simpa only [Ψ, Set.indicator_of_mem (Set.mem_compl hωN)] using hpq
  let S_Q : Set ℝ := Set.range (Rat.cast : ℚ → ℝ)
  let rawΦ (ω : Ω) (x : ℝ) : ℝ := if hx : x ∈ S_Q then Ψ hx.choose ω else 0
  have hraw_rat (ω : Ω) (q : ℚ) : rawΦ ω (q : ℝ) = Ψ q ω := by
    have hx : (q : ℝ) ∈ S_Q := ⟨q, rfl⟩
    simp only [rawΦ, hx, ↓reduceDIte, Rat.cast_injective hx.choose_spec]
  have hlipOn (ω : Ω) : LipschitzOnWith (Real.toNNReal (K ω)) (rawΦ ω) S_Q :=
    LipschitzOnWith.of_dist_le_mul fun _ ⟨p, hp⟩ _ ⟨q, hq⟩ ↦ by
      subst hp hq
      rw [hraw_rat, hraw_rat, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (K ω) (hT.1 ω)]
      exact hΨ_lip ω p q
  choose Φ hΦ_lip hΦ_eq using fun ω ↦ (hlipOn ω).extend_real
  have hΦ_rat (ω : Ω) (q : ℚ) : Φ ω (q : ℝ) = Ψ q ω :=
    (hΦ_eq ω ⟨q, rfl⟩).symm.trans (hraw_rat ω q)
  refine ⟨Φ, fun r ↦ ?_, fun r ↦ ?_, hΦ_lip, fun h0 ω ↦ ?_⟩
  · obtain ⟨q, hq⟩ := exists_rat_seq_tendsto r
    refine measurable_of_tendsto_metrizable (f := fun n ω ↦ Ψ (q n) ω)
      (fun n ↦ hΨ_meas (q n)) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    simpa only [Function.comp_def, hΦ_rat ω] using ((hΦ_lip ω).continuous.tendsto r).comp hq
  · obtain ⟨q, hq⟩ := exists_rat_seq_tendsto r
    have hstep (n : ℕ) : ∀ᵐ ω ∂μ,
        |T (KoetheFunctionSpace.const μ X r) ω - Ψ (q n) ω| ≤ K ω * |r - (q n : ℝ)| := by
      have hr := (KoetheFunctionSpace.toAEEqFun_const (μ := μ) (X := X) r) ▸ AEEqFun.coeFn_const Ω r
      have hqn := (KoetheFunctionSpace.toAEEqFun_const (μ := μ) (X := X) (q n : ℝ)) ▸
        AEEqFun.coeFn_const Ω (q n : ℝ)
      filter_upwards [hT.2 (KoetheFunctionSpace.const μ X r)
        (KoetheFunctionSpace.const μ X (q n : ℝ)), hΨ_ae (q n), hr, hqn] with ω hω hΨω hrω hqnω
      rw [← hΨω]; simpa only [hrω, hqnω, Function.const_apply] using hω
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    have hbound (n : ℕ) :
        |T (KoetheFunctionSpace.const μ X r) ω - Φ ω r| ≤ 2 * K ω * |r - (q n : ℝ)| := by
      have hωn := hω n; rw [← hΦ_rat ω (q n)] at hωn
      have hlip_n : |Φ ω (q n : ℝ) - Φ ω r| ≤ K ω * |r - (q n : ℝ)| := by
        simpa only [Real.dist_eq, Real.coe_toNNReal (K ω) (hT.1 ω), abs_sub_comm] using
          (hΦ_lip ω).dist_le_mul (q n : ℝ) r
      exact (abs_sub_le _ _ _).trans ((add_le_add hωn hlip_n).trans_eq (by ring))
    have htend : Tendsto (fun n ↦ 2 * K ω * |r - (q n : ℝ)|) atTop (nhds (2 * K ω * |r - r|)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hq).abs
    rw [sub_self, abs_zero, mul_zero] at htend
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' htend hbound))
  · rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, hΦ_rat ω 0]
    by_cases hωN : ω ∈ N
    · simp [Ψ, hωN]
    · have hnotE₀ : ω ∉ E₀ := fun h ↦ hωN (hEN (Or.inl h))
      simp only [E₀, h0, ↓reduceIte, Set.mem_ofPred_eq, not_not] at hnotE₀
      simp [Ψ, Set.mem_compl hωN, hnotE₀]

/-- Completed Lebesgue measure on `Set.Icc (0 : ℝ) 1`. -/
def completedIccVolume :
    Measure (NullMeasurableSpace (Set.Icc (0 : ℝ) 1)
      (Measure.comap Subtype.val (volume : Measure ℝ))) :=
  (Measure.comap Subtype.val (volume : Measure ℝ)).completion
theorem completedIccVolume_def :
    completedIccVolume = (Measure.comap Subtype.val (volume : Measure ℝ)).completion := by rfl

private lemma completedIccVolume_univ : completedIccVolume Set.univ = 1 := by
  change (Measure.comap Subtype.val (volume : Measure ℝ)) Set.univ = 1
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦ MeasurableSet.subtype_image measurableSet_Icc hs) volume MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

/-- `completedIccVolume` is a finite measure on `[0, 1]`. -/
instance instIsFiniteMeasureCompletedIccVolume : IsFiniteMeasure completedIccVolume where
  measure_univ_lt_top := by rw [completedIccVolume_univ]; exact ENNReal.one_lt_top

/-- `completedIccVolume` is a complete measure on `[0, 1]`. -/
instance instIsCompleteCompletedIccVolume : completedIccVolume.IsComplete := by
  rw [completedIccVolume_def]; infer_instance

/-- **Erratum disproof for unshifted `LipZero` representation**: over the finite, complete,
non-null Lebesgue probability space `[0, 1]`, `T := toAEEqFun ∘ invOneAddAbsOp` on `L¹` is
lattice Lipschitz into `L⁰`, yet admits no pointwise `LipZero ℝ 0` representation
`(T f) ω = Φ ω (f ω)` because `T 0 = 1 ≠ 0`. -/
theorem not_exists_lipZero_rep_invOneAddAbsOp_Icc :
    let Ω₀ := NullMeasurableSpace (Set.Icc (0 : ℝ) 1)
      (Measure.comap Subtype.val (volume : Measure ℝ))
    let μ_c : Measure Ω₀ := completedIccVolume
    let T : Lp ℝ 1 μ_c → (Ω₀ →ₘ[μ_c] ℝ) :=
      KoetheFunctionSpace.toAEEqFun (μ := μ_c) ∘ invOneAddAbsOp μ_c (Lp ℝ 1 μ_c)
    IsFiniteMeasure μ_c ∧ μ_c.IsComplete ∧ μ_c Set.univ ≠ 0 ∧
      IsBanachFunctionSpace μ_c (Lp ℝ 1 μ_c) ∧ IsLatticeLipschitzL0 μ_c T ∧
      ¬ ∃ Φ : Ω₀ → OptimalTransport.LipZero ℝ 0,
        ∀ f : Lp ℝ 1 μ_c, (T f : Ω₀ → ℝ) =ᵐ[μ_c] fun ω ↦ Φ ω (f ω) := by
  refine ⟨inferInstance, inferInstance, by rw [completedIccVolume_univ]; exact one_ne_zero,
    inferInstance, isLatticeLipschitz_invOneAddAbsOp completedIccVolume
      (Lp ℝ 1 completedIccVolume), ?_⟩
  rintro ⟨Φ, hΦ⟩
  have hT0 : ((KoetheFunctionSpace.toAEEqFun (μ := completedIccVolume) ∘
      invOneAddAbsOp completedIccVolume (Lp ℝ 1 completedIccVolume)) 0 : _ → ℝ) =ᵐ[
      completedIccVolume] fun _ ↦ (1 : ℝ) := by
    simp only [Function.comp_apply, invOneAddAbsOp_zero, KoetheFunctionSpace.toAEEqFun_constOne]
    exact AEEqFun.coeFn_const _ (1 : ℝ)
  have h10 : ∀ᵐ _ ∂completedIccVolume, (1 : ℝ) = 0 := by
    filter_upwards [hT0, hΦ 0, Lp.coeFn_zero ℝ 1 completedIccVolume] with ω h1 hrep h0
    rw [← h1, hrep, h0, Pi.zero_apply, OptimalTransport.LipZero.apply_basepoint]
  have huniv_zero : completedIccVolume Set.univ = 0 := by
    rw [← show {ω | ¬ ((1 : ℝ) = 0)} = Set.univ by ext; simp]; exact ae_iff.mp h10
  exact one_ne_zero (completedIccVolume_univ.symm.trans huniv_zero)

private lemma simpleFunc_eq_sum_indicatorConst (s : SimpleFunc Ω ℝ) :
    KoetheFunctionSpace.ofSimpleFunc μ X s =
      ∑ r ∈ s.range, KoetheFunctionSpace.indicatorConst μ X (s.measurableSet_fiber r) r := by
  apply KoetheFunctionSpace.ext_ae (μ := μ); rw [map_sum]
  have hterm (r : ℝ) (_ : r ∈ s.range) :=
    KoetheFunctionSpace.coeFn_toAEEqFun_indicatorConst (μ := μ) (X := X)
      (s.measurableSet_fiber r) r
  filter_upwards [KoetheFunctionSpace.coeFn_toAEEqFun_ofSimpleFunc (μ := μ) (X := X) s,
    AEEqFun.coeFn_fun_finsetSum s.range
      (fun r ↦ KoetheFunctionSpace.toAEEqFun (μ := μ)
        (KoetheFunctionSpace.indicatorConst μ X (s.measurableSet_fiber r) r)),
    s.range.eventually_all.mpr hterm] with ω hsω hsumω hrω
  rw [hsω, hsumω, Finset.sum_congr rfl fun r hr ↦ hrω r hr, Finset.sum_eq_single (s ω)]
  · simp
  · intro r _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
  · intro hnot; exact (hnot (s.mem_range_self ω)).elim

/-- **Repaired `LipZero` representation theorem**: on any Banach function space `X`, an operator
`T : X → (Ω →ₘ[μ] ℝ)` is lattice Lipschitz and satisfies `T 0 = 0` if and only if it is represented
`μ`-almost everywhere by pointwise composition with a family `Φ : Ω → OptimalTransport.LipZero ℝ 0`
measurable against every element of `OptimalTransport.ArensEellsSpace ℝ`. -/
theorem isLatticeLipschitzL0_and_map_zero_iff_exists_lipZero {T : X → (Ω →ₘ[μ] ℝ)} :
    (IsLatticeLipschitzL0 μ T ∧ T 0 = 0) ↔
      ∃ Φ : Ω → OptimalTransport.LipZero ℝ 0,
        (∀ f : X, (T f : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) ∧
        ∀ p : OptimalTransport.ArensEellsSpace ℝ,
          Measurable fun ω ↦ OptimalTransport.toLipZeroDual ℝ 0 p (Φ ω) := by
  refine ⟨fun ⟨⟨K, hTK⟩, hT0⟩ ↦ ?_, fun ⟨Φ, hrep, _⟩ ↦ ?_⟩
  · have hT : IsLatticeLipschitzL0 μ T := ⟨K, hTK⟩
    obtain ⟨Φ₀, hΦ_meas, hΦ_const, hΦ_lip, hΦ_zero⟩ :=
      exists_lipschitz_rep_of_isLatticeLipschitzL0With hTK
    let Φ (ω : Ω) : OptimalTransport.LipZero ℝ 0 :=
      ⟨Φ₀ ω, ⟨Real.toNNReal (K ω), hΦ_lip ω⟩, hΦ_zero hT0 ω⟩
    refine ⟨Φ, fun f ↦ ?_, (OptimalTransport.measurable_comp_toLipZeroDual_iff 0 Φ).mpr hΦ_meas⟩
    have hind_ae {A : Set Ω} (hA : MeasurableSet A) (r : ℝ) :
        (T (KoetheFunctionSpace.indicatorConst μ X hA r) : Ω → ℝ) =ᵐ[μ]
          A.indicator fun ω ↦ Φ ω r := by
      rw [KoetheFunctionSpace.indicatorConst_def]
      filter_upwards [hT.coeFn_apply_indicator_ae hT0 hA (KoetheFunctionSpace.const μ X r),
        hΦ_const r] with ω h1 h2
      by_cases hωA : ω ∈ A <;> simp [hωA, h1, h2, Φ]
    have hsimple_ae (s : SimpleFunc Ω ℝ) :
        (T (KoetheFunctionSpace.ofSimpleFunc μ X s) : Ω → ℝ) =ᵐ[μ] fun ω ↦ Φ ω (s ω) := by
      have hdisj : (s.range : Set ℝ).PairwiseDisjoint (fun r ↦ s ⁻¹' {r}) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hsum_T : T (KoetheFunctionSpace.ofSimpleFunc μ X s) =
          ∑ r ∈ s.range,
            T (KoetheFunctionSpace.indicatorConst μ X (s.measurableSet_fiber r) r) := by
        rw [simpleFunc_eq_sum_indicatorConst s]
        simpa only [KoetheFunctionSpace.indicatorConst_def] using
          apply_sum_indicator_of_disjoint hT hT0 s.range s.measurableSet_fiber hdisj
            (fun r ↦ KoetheFunctionSpace.const μ X r)
      rw [hsum_T]
      filter_upwards [AEEqFun.coeFn_fun_finsetSum s.range
          (fun r ↦ T (KoetheFunctionSpace.indicatorConst μ X (s.measurableSet_fiber r) r)),
        s.range.eventually_all.mpr fun r _ ↦ hind_ae (s.measurableSet_fiber r) r] with ω hsum hr
      rw [hsum, Finset.sum_congr rfl fun r hrm ↦ hr r hrm, Finset.sum_eq_single (s ω)]
      · simp
      · intro r _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
      · intro hnot; exact (hnot (s.mem_range_self ω)).elim
    let g : Ω → ℝ := KoetheFunctionSpace.toAEEqFun (μ := μ) f
    have hg_meas : Measurable g := (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable
    let sk : ℕ → SimpleFunc Ω ℝ := approxRealSimpleFunc g
    have hstep (k : ℕ) : ∀ᵐ ω ∂μ, |T f ω - Φ ω (sk k ω)| ≤ K ω * |g ω - sk k ω| := by
      filter_upwards [hTK.2 f (KoetheFunctionSpace.ofSimpleFunc μ X (sk k)), hsimple_ae (sk k),
        KoetheFunctionSpace.coeFn_toAEEqFun_ofSimpleFunc (μ := μ) (X := X) (sk k)]
        with ω hlip hTsk hsk
      rwa [hTsk, hsk] at hlip
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    have hbound (k : ℕ) : |T f ω - Φ ω (g ω)| ≤ 2 * K ω * |g ω - sk k ω| := by
      have hΦk : |Φ ω (sk k ω) - Φ ω (g ω)| ≤ K ω * |g ω - sk k ω| := by
        simpa only [Φ, OptimalTransport.LipZero.coe_mk, Real.dist_eq,
          Real.coe_toNNReal (K ω) (hTK.1 ω), abs_sub_comm] using
          (hΦ_lip ω).dist_le_mul (sk k ω) (g ω)
      exact (abs_sub_le _ _ _).trans ((add_le_add (hω k) hΦk).trans_eq (by ring))
    have htend : Tendsto (fun k ↦ 2 * K ω * |g ω - sk k ω|) atTop
        (nhds (2 * K ω * |g ω - g ω|)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_approxRealSimpleFunc hg_meas ω)).abs
    rw [sub_self, abs_zero, mul_zero] at htend
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' htend hbound))
  · refine ⟨⟨fun ω ↦ ‖Φ ω‖, fun ω ↦ norm_nonneg (Φ ω), fun f g ↦ ?_⟩, AEEqFun.ext ?_⟩
    · filter_upwards [hrep f, hrep g] with ω hfω hgω
      rw [hfω, hgω]; exact lipZero_abs_sub_le (Φ ω) _ _
    · have h0_ae : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
      have hf0 : (KoetheFunctionSpace.toAEEqFun (μ := μ) (0 : X) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) :=
        (map_zero (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X))) ▸ h0_ae
      filter_upwards [hrep 0, hf0, h0_ae] with ω hω hf0ω h0ω
      rw [hω, hf0ω, h0ω, Pi.zero_apply, OptimalTransport.LipZero.apply_basepoint]

/-- **Unshifted `LipZero` representation theorem**: on any Banach function space `X`, an operator
`T : X → (Ω →ₘ[μ] ℝ)` is lattice Lipschitz if and only if it decomposes `μ`-almost everywhere as an
`L⁰(μ)` shift `h` plus pointwise composition with an Arens–Eells-measurable `LipZero ℝ 0` family. -/
theorem isLatticeLipschitzL0_iff_exists_add_lipZero {T : X → (Ω →ₘ[μ] ℝ)} :
    IsLatticeLipschitzL0 μ T ↔
      ∃ (h : Ω →ₘ[μ] ℝ) (Φ : Ω → OptimalTransport.LipZero ℝ 0),
        (∀ f : X, (T f : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ h ω + Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) ∧
        ∀ p : OptimalTransport.ArensEellsSpace ℝ,
          Measurable fun ω ↦ OptimalTransport.toLipZeroDual ℝ 0 p (Φ ω) := by
  refine ⟨fun ⟨K, hTK⟩ ↦ ?_, fun ⟨h, Φ, hrep, _⟩ ↦ ?_⟩
  · let T₀ : X → (Ω →ₘ[μ] ℝ) := fun f ↦ T f - T 0
    have hT₀ : IsLatticeLipschitzL0 μ T₀ ∧ T₀ 0 = 0 := ⟨⟨K, hTK.1, fun f g ↦ by
      filter_upwards [hTK.2 f g, AEEqFun.coeFn_sub (T f) (T 0), AEEqFun.coeFn_sub (T g) (T 0)]
        with ω hω hfω hgω
      simpa only [T₀, hfω, hgω, Pi.sub_apply, sub_sub_sub_cancel_right] using hω⟩, sub_self (T 0)⟩
    obtain ⟨Φ, hΦ_rep, hΦ_meas⟩ :=
      isLatticeLipschitzL0_and_map_zero_iff_exists_lipZero.mp hT₀
    refine ⟨T 0, Φ, fun f ↦ ?_, hΦ_meas⟩
    filter_upwards [hΦ_rep f, AEEqFun.coeFn_sub (T f) (T 0)] with ω h1 h2
    rw [h2, Pi.sub_apply] at h1; linarith
  · refine ⟨fun ω ↦ ‖Φ ω‖, fun ω ↦ norm_nonneg (Φ ω), fun f g ↦ ?_⟩
    filter_upwards [hrep f, hrep g] with ω hfω hgω
    rw [hfω, hgω, add_sub_add_left_eq_sub]; exact lipZero_abs_sub_le (Φ ω) _ _

end Representation

/-! ### 6. Non-Separability and Non-Strongly-Measurable Counterexamples -/

section Counterexamples

private lemma countable_of_dist_eq_one_in_separable {α E : Type*} [MetricSpace E] {s : Set E}
    (hs : TopologicalSpace.IsSeparable s) (f : α → s)
    (hdist : ∀ a b : α, a ≠ b → dist (f a).1 (f b).1 = 1) : Countable α := by
  have _ : TopologicalSpace.SeparableSpace s := hs.separableSpace
  have hdisj : Pairwise fun a b ↦
      Disjoint (Metric.ball (f a) (1 / 2)) (Metric.ball (f b) (1 / 2)) :=
    fun a b hne ↦ Metric.ball_disjoint_ball (by rw [Subtype.dist_eq, hdist a b hne]; norm_num)
  exact hdisj.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))

/-- The `1 / 4`-truncated `1`-Lipschitz separating family bundled in `ℝ →ᵇ ℝ`. -/
def lipZeroSepBddQuarter (S : Set ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S)
    (lipZero_continuous (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S)) (1 / 4)
    (fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (OptimalTransport.lipZeroSepFamily_nonneg _ _ _ _)]
      exact OptimalTransport.lipZeroSepFamily_le _ _ _ _)

/-- Whenever `S \ {0} ≠ D \ {0}`, `lipZeroSepBddQuarter S` and `lipZeroSepBddQuarter D` are at
uniform distance at least `1 / 4`. -/
theorem dist_lipZeroSepBddQuarter_ge_quarter {S D : Set ℕ} (hSD : S \ {0} ≠ D \ {0}) :
    1 / 4 ≤ dist (lipZeroSepBddQuarter S) (lipZeroSepBddQuarter D) := by
  obtain ⟨n, -, hn⟩ := OptimalTransport.exists_nat_ne_zero_abs_lipZeroSepFamily_sub_eq
    (c := 1 / 4) (by norm_num) (by norm_num) hSD
  have hle := BoundedContinuousFunction.dist_coe_le_dist
    (f := lipZeroSepBddQuarter S) (g := lipZeroSepBddQuarter D) (n : ℝ)
  have hS : (lipZeroSepBddQuarter S : ℝ → ℝ) (n : ℝ) =
      OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S (n : ℝ) := rfl
  have hD : (lipZeroSepBddQuarter D : ℝ → ℝ) (n : ℝ) =
      OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) D (n : ℝ) := rfl
  rwa [Real.dist_eq, hS, hD, hn] at hle

/-- Whenever `S \ {0} ≠ D \ {0}`, the `1 / 4`-truncated separating functions have Lipschitz-norm
distance `1` in `OptimalTransport.LipZero ℝ 0`. -/
theorem norm_lipZeroSepFamily_quarter {S D : Set ℕ} (hSD : S \ {0} ≠ D \ {0}) :
    ‖OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S -
      OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) D‖ = 1 :=
  OptimalTransport.norm_lipZeroSepFamily_sub (by norm_num) (by norm_num) (by norm_num) hSD

section NonMeasurableWeight
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Submodule `{h * u | u ∈ L^∞(μ)}` of `Filter.Germ (ae μ) ℝ` consisting of `μ`-a.e. equivalence
classes whose pointwise quotient by `h` lies in `L^∞(μ)`. -/
def weightedLpTopSubmodule (μ : Measure Ω) (h : Ω → ℝ) : Submodule ℝ (Filter.Germ (ae μ) ℝ) where
  carrier := {z : Filter.Germ (ae μ) ℝ |
    ∃ u : Lp ℝ ∞ μ, z = (h : Filter.Germ (ae μ) ℝ) * ((u : Ω → ℝ) : Filter.Germ (ae μ) ℝ)}
  zero_mem' := ⟨0, by
    symm; rw [← Filter.Germ.coe_zero]; refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [Lp.coeFn_zero ℝ ∞ μ] with ω hω
    change h ω * (0 : Lp ℝ ∞ μ) ω = 0; rw [hω, Pi.zero_apply, mul_zero]⟩
  add_mem' := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ + u₂, by
    rw [hu₁, hu₂, ← mul_add]; congr 1; exact Filter.Germ.coe_eq.mpr (Lp.coeFn_add u₁ u₂).symm⟩
  smul_mem' := fun c _ ⟨u, hu⟩ ↦ ⟨c • u, by
    rw [hu]; refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [Lp.coeFn_smul c u] with ω hω
    change c * (h ω * u ω) = h ω * (c • u : Lp ℝ ∞ μ) ω
    rw [hω, Pi.smul_apply, smul_eq_mul]; ring⟩

/-- Type carrier of `weightedLpTopSubmodule μ h`. -/
abbrev WeightedLpTopGerm (μ : Measure Ω) (h : Ω → ℝ) : Type _ := weightedLpTopSubmodule μ h

/-- Pointwise multiplication `f ↦ [h * f]` from `L^∞(μ)` into `WeightedLpTopGerm μ h`. -/
def weightedMulOp (μ : Measure Ω) (h : Ω → ℝ) (f : Lp ℝ ∞ μ) : WeightedLpTopGerm μ h :=
  ⟨(h : Filter.Germ (ae μ) ℝ) * ((f : Ω → ℝ) : Filter.Germ (ae μ) ℝ), f, rfl⟩

/-- If `0 ≤ h ω ≤ K` everywhere on `Ω`, then `weightedMulOp μ h` satisfies the `K`-lattice
Lipschitz inequality in `Filter.Germ (ae μ) ℝ`. -/
theorem abs_weightedMulOp_sub_le {μ : Measure Ω} {h : Ω → ℝ} {K : ℝ}
    (hh0 : ∀ ω, 0 ≤ h ω) (hhK : ∀ ω, h ω ≤ K) (f g : Lp ℝ ∞ μ) :
    |(weightedMulOp μ h f : Filter.Germ (ae μ) ℝ) - (weightedMulOp μ h g : Filter.Germ (ae μ) ℝ)| ≤
      K • |((f : Ω → ℝ) : Filter.Germ (ae μ) ℝ) - ((g : Ω → ℝ) : Filter.Germ (ae μ) ℝ)| := by
  change |(((fun ω ↦ h ω * f ω - h ω * g ω) : Ω → ℝ) : Filter.Germ (ae μ) ℝ)| ≤
    (((fun ω ↦ K * |f ω - g ω|) : Ω → ℝ) : Filter.Germ (ae μ) ℝ)
  refine Filter.Germ.coe_le.mpr (Eventually.of_forall fun ω ↦ ?_)
  change max (h ω * f ω - h ω * g ω) (-(h ω * f ω - h ω * g ω)) ≤ K * |f ω - g ω|
  rw [← abs_eq_max_neg, ← mul_sub, abs_mul, abs_of_nonneg (hh0 ω)]
  exact mul_le_mul_of_nonneg_right (hhK ω) (abs_nonneg _)

/-- If `h : Ω → ℝ` is nonnegative and not `μ`-a.e. measurable, then `ω ↦ linearEmbed (h ω)` into
`OptimalTransport.LipZero ℝ 0` is not `μ`-a.e. measurable. -/
theorem not_aemeasurable_linearEmbed_comp {μ : Measure Ω} {h : Ω → ℝ} (hh0 : ∀ ω, 0 ≤ h ω)
    (hhm : ¬ AEMeasurable h μ) :
    ¬ AEMeasurable (fun ω ↦ OptimalTransport.LipZero.linearEmbed (h ω)) μ := fun hm ↦
  hhm ((funext fun ω ↦ (OptimalTransport.LipZero.norm_linearEmbed (h ω)).trans
    (abs_of_nonneg (hh0 ω))) ▸ continuous_norm.measurable.comp_aemeasurable hm)

/-- Concrete Vitali witness on `[0, 1]`: there exists `h : ℝ → ℝ` with `1 ≤ h w ≤ 2` everywhere
that is not `μ₀`-a.e. measurable for `μ₀ := volume.restrict (Set.Icc 0 1)`, so
`w ↦ linearEmbed (h w)` is not `μ₀`-a.e. measurable while `weightedMulOp μ₀ h` is `2`-lattice
Lipschitz. -/
theorem exists_nonmeasurable_bounded_weight_Icc :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    ∃ h : ℝ → ℝ, (∀ w, 1 ≤ h w ∧ h w ≤ 2) ∧ ¬ AEMeasurable h μ₀ ∧
      ¬ AEMeasurable (fun w ↦ OptimalTransport.LipZero.linearEmbed (h w)) μ₀ ∧
      ∀ f g : Lp ℝ ∞ μ₀,
        |(weightedMulOp μ₀ h f : Filter.Germ (ae μ₀) ℝ) -
            (weightedMulOp μ₀ h g : Filter.Germ (ae μ₀) ℝ)| ≤
          (2 : ℝ) •
            |((f : ℝ → ℝ) : Filter.Germ (ae μ₀) ℝ) - ((g : ℝ → ℝ) : Filter.Germ (ae μ₀) ℝ)| := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let V : Set ℝ := Descriptive.vitaliSetIco
  let h : ℝ → ℝ := fun w ↦ 1 + V.indicator (fun _ ↦ (1 : ℝ)) w
  have hh_bdd (w : ℝ) : 1 ≤ h w ∧ h w ≤ 2 := by
    by_cases hw : w ∈ V
    · simp [h, hw]; norm_num
    · simp [h, hw]
  have hnot_aem : ¬ AEMeasurable h μ₀ := fun hm ↦ by
    have hpre : h ⁻¹' Set.Ioi (3 / 2 : ℝ) = V := by
      ext w; by_cases hw : w ∈ V <;> simp [h, hw] <;> norm_num
    obtain ⟨t, htm, hVt⟩ := hpre ▸ (hm.nullMeasurable measurableSet_Ioi : NullMeasurableSet _ μ₀)
    have hV_sub : V ⊆ Set.Icc (0 : ℝ) 1 :=
      Descriptive.vitaliSetIco_subset_Ico.trans Set.Ico_subset_Icc_self
    have hVt_ae : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → (x ∈ V ↔ x ∈ t) :=
      (ae_restrict_iff' measurableSet_Icc).mp hVt
    refine Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet
      ⟨t ∩ Set.Icc (0 : ℝ) 1, htm.inter measurableSet_Icc, ?_⟩
    filter_upwards [hVt_ae] with x hx
    exact ⟨fun hxV ↦ ⟨(hx (hV_sub hxV)).mp hxV, hV_sub hxV⟩,
      fun ⟨hxt, hxI⟩ ↦ (hx hxI).mpr hxt⟩
  exact ⟨h, hh_bdd, hnot_aem,
    not_aemeasurable_linearEmbed_comp (fun w ↦ zero_le_one.trans (hh_bdd w).1) hnot_aem,
    abs_weightedMulOp_sub_le (fun w ↦ zero_le_one.trans (hh_bdd w).1) (fun w ↦ (hh_bdd w).2)⟩

end NonMeasurableWeight

section CountingMeasureWitness

/-- The uncountable `1`-separated subset `{lipZeroSepFamily (1/4) S | S : Set ℕ}` in
`OptimalTransport.LipZero ℝ 0`. -/
def lipZeroSepRangeQuarter : Set (OptimalTransport.LipZero ℝ 0) :=
  Set.range fun S : Set ℕ ↦ OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S

/-- The indicator map `N.indicator id` on `OptimalTransport.LipZero ℝ 0` supported on
`lipZeroSepRangeQuarter`. -/
def lipZeroSepIndicator : OptimalTransport.LipZero ℝ 0 → OptimalTransport.LipZero ℝ 0 :=
  lipZeroSepRangeQuarter.indicator id

private lemma isClosed_lipZeroSepRangeQuarter : IsClosed lipZeroSepRangeQuarter := by
  rw [← closure_subset_iff_isClosed]; intro x hx; by_contra hxN
  obtain ⟨_, ⟨S₁, rfl⟩, _⟩ := Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num)
  have hxy₁ : 0 < dist x (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S₁) :=
    dist_pos.mpr fun h ↦ hxN (h ▸ ⟨S₁, rfl⟩)
  obtain ⟨_, ⟨S₂, rfl⟩, hy₂⟩ := Metric.mem_closure_iff.mp hx
    (min (1 / 2) (dist x (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S₁)))
    (lt_min (by norm_num) hxy₁)
  have hSD : S₁ \ {0} ≠ S₂ \ {0} := fun heq ↦ (lt_min_iff.mp hy₂).2.ne' <| by
    congr 1; exact DFunLike.ext _ _ fun r ↦ by
      rw [OptimalTransport.lipZeroSepFamily_apply, OptimalTransport.lipZeroSepFamily_apply, heq]
  have hd1 : dist (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S₁)
      (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S₂) = 1 := by
    rw [dist_eq_norm, norm_lipZeroSepFamily_quarter hSD]
  have htri := dist_triangle (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S₁) x
    (OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) S₂)
  rw [dist_comm _ x, hd1] at htri; linarith [(lt_min_iff.mp hy₂).1]

/-- `lipZeroSepIndicator` is not Borel strongly measurable on `OptimalTransport.LipZero ℝ 0`
because its range is non-separable. -/
theorem not_stronglyMeasurable_lipZeroSepIndicator : ¬ StronglyMeasurable lipZeroSepIndicator := by
  intro hsm
  have hcnt : Countable (Set ℕ) := countable_of_dist_eq_one_in_separable hsm.isSeparable_range
    (fun S ↦ ⟨OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) (Nat.succ '' S),
      ⟨OptimalTransport.lipZeroSepFamily (1 / 4) (by norm_num) (Nat.succ '' S), by
        simp [lipZeroSepIndicator, lipZeroSepRangeQuarter]⟩⟩)
    fun S₁ S₂ hne ↦ by
      rw [dist_eq_norm]; refine norm_lipZeroSepFamily_quarter fun heq ↦ hne (Set.ext fun n ↦ ?_)
      have hm : n + 1 ∈ (Nat.succ '' S₁) \ {0} ↔ n + 1 ∈ (Nat.succ '' S₂) \ {0} := by rw [heq]
      simpa [Nat.succ_ne_zero] using hm
  obtain ⟨f, hf⟩ := hcnt
  exact Function.cantor_surjective (fun n ↦ {k : ℕ | ∃ S : Set ℕ, f S = n ∧ k ∈ S}) fun S ↦
    ⟨f S, Set.ext fun k ↦ ⟨fun ⟨T, hT, hk⟩ ↦ hf hT ▸ hk, fun hk ↦ ⟨S, rfl, hk⟩⟩⟩

/-- `lipZeroSepIndicator` is not `Measure.count`-a.e. strongly measurable on
`OptimalTransport.LipZero ℝ 0`. -/
theorem not_aestronglyMeasurable_lipZeroSepIndicator :
    ¬ AEStronglyMeasurable lipZeroSepIndicator Measure.count := fun hae ↦
  not_stronglyMeasurable_lipZeroSepIndicator
    ((funext (Measure.ae_count_iff.mp hae.ae_eq_mk)) ▸ hae.stronglyMeasurable_mk)

private lemma aemeasurable_lipZeroSepIndicator_eval (x : ℝ) :
    AEMeasurable (fun ω ↦ lipZeroSepIndicator ω x)
      (Measure.count : Measure (OptimalTransport.LipZero ℝ 0)) := by
  have heq : (fun ω ↦ lipZeroSepIndicator ω x) =
      lipZeroSepRangeQuarter.indicator
        (OptimalTransport.toLipZeroDual ℝ 0 (OptimalTransport.ArensEellsSpace.molecule 0 x)) := by
    funext ω; by_cases hω : ω ∈ lipZeroSepRangeQuarter
    · rw [lipZeroSepIndicator, Set.indicator_of_mem hω, Set.indicator_of_mem hω, id_eq,
        OptimalTransport.toLipZeroDual_molecule]
    · simp [lipZeroSepIndicator, hω]
  rw [heq]; exact ((OptimalTransport.toLipZeroDual ℝ 0
    (OptimalTransport.ArensEellsSpace.molecule 0 x)).continuous.measurable.indicator
      isClosed_lipZeroSepRangeQuarter.measurableSet).aemeasurable

private lemma norm_lipZeroSepIndicator_le_one (ω : OptimalTransport.LipZero ℝ 0) :
    ‖lipZeroSepIndicator ω‖ ≤ 1 := by
  by_cases hω : ω ∈ lipZeroSepRangeQuarter
  · rw [lipZeroSepIndicator, Set.indicator_of_mem hω, id_eq]; obtain ⟨S, rfl⟩ := hω
    exact (OptimalTransport.norm_lipZeroSepFamily (c := 1 / 4) (by norm_num) (by norm_num) S).le
  · simp [lipZeroSepIndicator, hω]

/-- Pointwise superposition operator `r ↦ (ω ↦ lipZeroSepIndicator ω (r ω))` on
`Lp ℝ ∞ Measure.count`. -/
def countSepSuperpositionOp
    (r : Lp ℝ ∞ (Measure.count : Measure (OptimalTransport.LipZero ℝ 0))) :
    Lp ℝ ∞ (Measure.count : Measure (OptimalTransport.LipZero ℝ 0)) :=
  KoetheFunctionSpace.ofAbsLe (unitSuperposition_abs_le Measure.count (Lp ℝ ∞ Measure.count)
    aemeasurable_lipZeroSepIndicator_eval norm_lipZeroSepIndicator_le_one r)

/-- `countSepSuperpositionOp` is lattice Lipschitz on `Lp ℝ ∞ Measure.count` with bound
`ω ↦ ‖lipZeroSepIndicator ω‖` (hence `IsLatticeLipschitz`). -/
theorem isLatticeLipschitzWith_countSepSuperpositionOp :
    IsLatticeLipschitzWith (Measure.count : Measure (OptimalTransport.LipZero ℝ 0))
      (fun ω ↦ ‖lipZeroSepIndicator ω‖) countSepSuperpositionOp := by
  rw [isLatticeLipschitzWith_iff_comp_toAEEqFun]
  have heq : (KoetheFunctionSpace.toAEEqFun (μ := Measure.count) ∘ countSepSuperpositionOp) =
      superpositionL0 Measure.count (Lp ℝ ∞ Measure.count) lipZeroSepIndicator
        aemeasurable_lipZeroSepIndicator_eval :=
    funext fun r ↦ KoetheFunctionSpace.toAEEqFun_ofAbsLe _
  rw [heq]; exact isLatticeLipschitzL0With_superpositionL0 Measure.count (Lp ℝ ∞ Measure.count)
    lipZeroSepIndicator aemeasurable_lipZeroSepIndicator_eval

/-- `countSepSuperpositionOp` is lattice Lipschitz on `Lp ℝ ∞ Measure.count`. -/
theorem isLatticeLipschitz_countSepSuperpositionOp :
    IsLatticeLipschitz (Measure.count : Measure (OptimalTransport.LipZero ℝ 0))
      countSepSuperpositionOp := ⟨_, isLatticeLipschitzWith_countSepSuperpositionOp⟩

end CountingMeasureWitness

section DyadicWitness

private abbrev dyadicZeroDigits (w : ℝ) : Set ℕ := {i : ℕ | 1 ≤ i ∧ ⌊(2 : ℝ) ^ i * w⌋₊ % 2 = 0}

/-- Binary-digit map `ℝ → OptimalTransport.LipZero ℝ 0` sending `w ∈ [0, 1)` to
`lipZeroSepFamily (1 / 2)` at `{i : ℕ | 1 ≤ i ∧ ⌊2^i * w⌋₊ % 2 = 0}` and `0` outside `[0, 1)`. -/
def dyadicLipZeroMap (w : ℝ) : OptimalTransport.LipZero ℝ 0 :=
  if w ∈ Set.Ico (0 : ℝ) 1 then
    OptimalTransport.lipZeroSepFamily (1 / 2) (by norm_num) (dyadicZeroDigits w) else 0
theorem dyadicLipZeroMap_def (w : ℝ) :
    dyadicLipZeroMap w = if w ∈ Set.Ico (0 : ℝ) 1 then
      OptimalTransport.lipZeroSepFamily (1 / 2) (by norm_num)
        {i : ℕ | 1 ≤ i ∧ ⌊(2 : ℝ) ^ i * w⌋₊ % 2 = 0} else 0 := by rfl

private lemma dyadicTerm_eq_iInf {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) (r : ℝ) :
    dyadicLipZeroMap w r = ⨅ i : ℕ, if i = 0 then min (1 / 2) |r|
      else if ⌊(2 : ℝ) ^ i * w⌋₊ % 2 = 0 then min (1 / 2) |r - (i : ℝ)| else 1 / 2 := by
  let d : ℕ → ℝ := fun i ↦ if i = 0 then min (1 / 2) |r|
    else if ⌊(2 : ℝ) ^ i * w⌋₊ % 2 = 0 then min (1 / 2) |r - (i : ℝ)| else 1 / 2
  have hbdd : BddBelow (Set.range d) :=
    ⟨0, Set.forall_mem_range.mpr fun i ↦ by dsimp only [d]; split_ifs <;> positivity⟩
  let A : Set ℝ := insert (0 : ℝ) ((Nat.cast : ℕ → ℝ) '' (dyadicZeroDigits w \ {0}))
  have hmap : dyadicLipZeroMap w =
      OptimalTransport.lipZeroSepFamily (1 / 2) (by norm_num) (dyadicZeroDigits w) := by
    rw [dyadicLipZeroMap_def]; simp [hw]
  rw [hmap, OptimalTransport.lipZeroSepFamily_apply]
  change min (1 / 2) (Metric.infDist r A) = ⨅ i, d i
  refine le_antisymm (le_ciInf fun i ↦ ?_)
    (le_min ((ciInf_le hbdd 0).trans (by simp only [d, ↓reduceIte]; exact min_le_left _ _))
      ((Metric.le_infDist (Set.insert_nonempty 0 _)).mpr fun a ha ↦ ?_))
  · by_cases hi0 : i = 0
    · subst hi0; simp only [d, ↓reduceIte]
      exact min_le_min_left (1 / 2)
        ((Metric.infDist_le_dist_of_mem (Set.mem_insert 0 _)).trans_eq (by simp))
    · have hdi : d i = if ⌊(2 : ℝ) ^ i * w⌋₊ % 2 = 0 then min (1 / 2) |r - (i : ℝ)| else 1 / 2 := by
        simp [d, hi0]
      rw [hdi]; split_ifs with hmod
      · have hi_mem : (i : ℝ) ∈ A :=
          Set.mem_insert_of_mem 0 ⟨i, ⟨⟨Nat.one_le_iff_ne_zero.mpr hi0, hmod⟩, hi0⟩, rfl⟩
        exact min_le_min_left (1 / 2)
          ((Metric.infDist_le_dist_of_mem hi_mem).trans_eq (Real.dist_eq r i))
      · exact min_le_left _ _
  · rcases ha with rfl | ⟨k, ⟨⟨_, hkm⟩, hk0⟩, rfl⟩
    · exact (ciInf_le hbdd 0).trans (by simp [d])
    · have hk_ne : k ≠ 0 := Set.notMem_singleton_iff.mp hk0
      have hdk : d k = min (1 / 2) |r - (k : ℝ)| := by simp [d, hk_ne, hkm]
      exact (ciInf_le hbdd k).trans (hdk ▸ (Real.dist_eq r (k : ℝ)).symm ▸ min_le_right _ _)

/-- Every predual functional `p ∈ OptimalTransport.ArensEellsSpace ℝ` composed with
`dyadicLipZeroMap` is Borel measurable on `ℝ`. -/
theorem measurable_toLipZeroDual_dyadicLipZeroMap (p : OptimalTransport.ArensEellsSpace ℝ) :
    Measurable fun w ↦ OptimalTransport.toLipZeroDual ℝ 0 p (dyadicLipZeroMap w) := by
  refine ((OptimalTransport.measurable_comp_toLipZeroDual_iff 0 dyadicLipZeroMap).mpr fun r ↦ ?_) p
  let d : ℕ → ℝ → ℝ := fun i w ↦ if i = 0 then min (1 / 2) |r|
    else if ⌊(2 : ℝ) ^ i * w⌋₊ % 2 = 0 then min (1 / 2) |r - (i : ℝ)| else 1 / 2
  have hd_meas (i : ℕ) : Measurable (d i) := by
    by_cases hi0 : i = 0
    · subst hi0; simpa only [d, ↓reduceIte] using measurable_const
    · have hdi : d i = fun w ↦
          if ⌊(2 : ℝ) ^ i * w⌋₊ % 2 = 0 then min (1 / 2) |r - (i : ℝ)| else 1 / 2 := by
        funext w; simp [d, hi0]
      rw [hdi]; refine Measurable.ite ?_ measurable_const measurable_const
      exact ((measurable_of_countable fun n : ℕ ↦ n % 2).comp
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id)))
        (MeasurableSet.singleton 0)
  have heq : (fun w ↦ dyadicLipZeroMap w r) =
      (Set.Ico (0 : ℝ) 1).indicator (fun w ↦ ⨅ i : ℕ, d i w) := by
    funext w; by_cases hw : w ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hw, dyadicTerm_eq_iInf hw r]
    · simp [dyadicLipZeroMap_def, hw]
  rw [heq]; exact (Measurable.iInf hd_meas).indicator measurableSet_Ico

private lemma aemeasurable_dyadicLipZeroMap_eval (μ : Measure ℝ) (x : ℝ) :
    AEMeasurable (fun w ↦ dyadicLipZeroMap w x) μ :=
  (((OptimalTransport.measurable_comp_toLipZeroDual_iff 0 dyadicLipZeroMap).mp
    measurable_toLipZeroDual_dyadicLipZeroMap) x).aemeasurable

private lemma norm_dyadicLipZeroMap_le_one (w : ℝ) : ‖dyadicLipZeroMap w‖ ≤ 1 := by
  rw [dyadicLipZeroMap_def]; split_ifs
  · exact (OptimalTransport.norm_lipZeroSepFamily (c := 1 / 2) (by norm_num) (by norm_num) _).le
  · simp

section DyadicSuperposition
variable (μ : Measure ℝ)
  (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

/-- Pointwise superposition operator `f ↦ (w ↦ dyadicLipZeroMap w (f w))` on any Köthe function
space `X` over `(ℝ, μ)` (in particular any Banach function space over `volume.restrict (Icc 0 1)`
such as `Lp ℝ 1`). -/
def dyadicSuperpositionOp (f : X) : X :=
  KoetheFunctionSpace.ofAbsLe (unitSuperposition_abs_le μ X
    (aemeasurable_dyadicLipZeroMap_eval μ) norm_dyadicLipZeroMap_le_one f)

/-- `μ`-almost-everywhere evaluation of `dyadicSuperpositionOp μ X f`. -/
theorem coeFn_toAEEqFun_dyadicSuperpositionOp (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (dyadicSuperpositionOp μ X f) : ℝ → ℝ) =ᵐ[μ]
      fun w ↦ dyadicLipZeroMap w (KoetheFunctionSpace.toAEEqFun (μ := μ) f w) := by
  change (KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.ofAbsLe _) : ℝ → ℝ) =ᵐ[μ] _
  rw [KoetheFunctionSpace.toAEEqFun_ofAbsLe]
  exact coeFn_superpositionL0 μ X dyadicLipZeroMap (aemeasurable_dyadicLipZeroMap_eval μ) f

/-- `dyadicSuperpositionOp μ X` is `1`-lattice Lipschitz on `X`. -/
theorem isLatticeLipschitzWith_dyadicSuperpositionOp :
    IsLatticeLipschitzWith μ 1 (dyadicSuperpositionOp μ X) := by
  rw [isLatticeLipschitzWith_iff]; refine ⟨fun _ ↦ zero_le_one, fun f g ↦ ?_⟩
  filter_upwards [coeFn_toAEEqFun_dyadicSuperpositionOp μ X f,
    coeFn_toAEEqFun_dyadicSuperpositionOp μ X g] with w hfw hgw
  rw [hfw, hgw, Pi.one_apply, one_mul]; exact (lipZero_abs_sub_le _ _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_dyadicLipZeroMap_le_one w) (abs_nonneg _)).trans_eq
      (one_mul _))

/-- `dyadicSuperpositionOp μ X` is lattice Lipschitz on `X`. -/
theorem isLatticeLipschitz_dyadicSuperpositionOp :
    IsLatticeLipschitz μ (dyadicSuperpositionOp μ X) :=
  ⟨1, isLatticeLipschitzWith_dyadicSuperpositionOp μ X⟩

end DyadicSuperposition

private lemma nat_floor_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ⌊2 * x⌋₊ = 2 * ⌊x⌋₊ + ⌊2 * x⌋₊ % 2 := by
  have hlo : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.le_floor (by
    push_cast; exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))
  have hhi : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := (Nat.floor_lt (by positivity)).mpr (by
    push_cast; linarith [Nat.lt_floor_add_one x])
  omega

private lemma dyadicZeroDigits_injOn : Set.InjOn dyadicZeroDigits (Set.Ico (0 : ℝ) 1) := by
  intro w₁ hw₁ w₂ hw₂ hdig
  have hfloor_eq (N : ℕ) : ⌊(2 : ℝ) ^ N * w₁⌋₊ = ⌊(2 : ℝ) ^ N * w₂⌋₊ := by
    induction N with
    | zero => simp [Nat.floor_eq_zero.mpr hw₁.2, Nat.floor_eq_zero.mpr hw₂.2]
    | succ N ih =>
      have hmod_iff : N + 1 ∈ dyadicZeroDigits w₁ ↔ N + 1 ∈ dyadicZeroDigits w₂ := by rw [hdig]
      dsimp only [dyadicZeroDigits, Set.mem_ofPred_eq] at hmod_iff
      have hmod : ⌊(2 : ℝ) ^ (N + 1) * w₁⌋₊ % 2 = ⌊(2 : ℝ) ^ (N + 1) * w₂⌋₊ % 2 := by omega
      have h1 : (2 : ℝ) ^ (N + 1) * w₁ = 2 * ((2 : ℝ) ^ N * w₁) := by ring
      have h2 : (2 : ℝ) ^ (N + 1) * w₂ = 2 * ((2 : ℝ) ^ N * w₂) := by ring
      rw [h1, nat_floor_two_mul (mul_nonneg (by positivity) hw₁.1),
        h2, nat_floor_two_mul (mul_nonneg (by positivity) hw₂.1), ← h1, ← h2, ih, hmod]
  have habs_lt (N : ℕ) : |w₁ - w₂| ≤ (1 / 2 : ℝ) ^ N := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have h1 := Nat.floor_le (mul_nonneg hpos.le hw₁.1)
    have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ N * w₁)
    have h3 := Nat.floor_le (mul_nonneg hpos.le hw₂.1)
    have h4 := Nat.lt_floor_add_one ((2 : ℝ) ^ N * w₂)
    rw [hfloor_eq N] at h1 h2
    have hmul : |(2 : ℝ) ^ N * (w₁ - w₂)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_pos hpos, ← le_div_iff₀' hpos, one_div, ← inv_pow, ← one_div] at hmul
  have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' htend habs_lt))

private lemma norm_dyadicLipZeroMap_sub {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Ico (0 : ℝ) 1)
    (hw₂ : w₂ ∈ Set.Ico (0 : ℝ) 1) (hne : w₁ ≠ w₂) :
    ‖dyadicLipZeroMap w₁ - dyadicLipZeroMap w₂‖ = 1 := by
  have hdig_ne : dyadicZeroDigits w₁ \ {0} ≠ dyadicZeroDigits w₂ \ {0} := fun heq ↦
    hne <| dyadicZeroDigits_injOn hw₁ hw₂ <| Set.ext fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp [dyadicZeroDigits]
      · have hk : k ∈ dyadicZeroDigits w₁ \ {0} ↔ k ∈ dyadicZeroDigits w₂ \ {0} := by rw [heq]
        simpa [hk0] using hk
  have hm₁ : dyadicLipZeroMap w₁ =
      OptimalTransport.lipZeroSepFamily (1 / 2) (by norm_num) (dyadicZeroDigits w₁) := by
    rw [dyadicLipZeroMap_def]; simp [hw₁]
  have hm₂ : dyadicLipZeroMap w₂ =
      OptimalTransport.lipZeroSepFamily (1 / 2) (by norm_num) (dyadicZeroDigits w₂) := by
    rw [dyadicLipZeroMap_def]; simp [hw₂]
  rw [hm₁, hm₂]
  exact OptimalTransport.norm_lipZeroSepFamily_sub (by norm_num) (by norm_num) (by norm_num) hdig_ne

/-- `dyadicLipZeroMap` is not `μ₀`-almost-everywhere strongly measurable on
`μ₀ := volume.restrict (Set.Icc 0 1)`. -/
theorem not_aestronglyMeasurable_dyadicLipZeroMap :
    ¬ AEStronglyMeasurable dyadicLipZeroMap
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  intro hae
  let g := hae.mk dyadicLipZeroMap
  let E : Set ℝ := {w ∈ Set.Ico (0 : ℝ) 1 | dyadicLipZeroMap w = g w}
  have hcnt : E.Countable := Set.countable_coe_iff.mp <|
    countable_of_dist_eq_one_in_separable hae.stronglyMeasurable_mk.isSeparable_range
      (fun w : E ↦ ⟨g w.1, ⟨w.1, rfl⟩⟩) fun u v hne ↦ by
        change dist (g u.1) (g v.1) = 1
        rw [← u.2.2, ← v.2.2, dist_eq_norm]
        exact norm_dyadicLipZeroMap_sub u.2.1 v.2.1 (Subtype.coe_ne_coe.mpr hne)
  have hμ₀_E : μ₀ E = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ E).trans_eq (hcnt.measure_zero volume))
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ E ∪ {w | dyadicLipZeroMap w ≠ g w} := fun w hw ↦ by
    by_cases h : dyadicLipZeroMap w = g w
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr h
  have h1 : μ₀ (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr Set.Ico_subset_Icc_self, Real.volume_Ico]; norm_num
  have hle : μ₀ (Set.Ico (0 : ℝ) 1) ≤ 0 := (measure_mono hsub).trans
    ((measure_union_le _ _).trans_eq (by rw [hμ₀_E, ae_iff.mp hae.ae_eq_mk, add_zero]))
  exact one_ne_zero (nonpos_iff_eq_zero.mp (h1 ▸ hle))

/-- `dyadicLipZeroMap` is not Borel strongly measurable on `ℝ`. -/
theorem not_stronglyMeasurable_dyadicLipZeroMap : ¬ StronglyMeasurable dyadicLipZeroMap :=
  fun h ↦ not_aestronglyMeasurable_dyadicLipZeroMap h.aestronglyMeasurable

/-- Combined Lebesgue `[0, 1]` witness on `L¹`: `dyadicLipZeroMap` is predual-measurable and
induces a `1`-lattice Lipschitz operator on the Banach function space `Lp ℝ 1 μ₀`, yet is neither
`μ₀`-a.e. strongly measurable nor Borel strongly measurable. -/
theorem dyadicLipZeroMap_lp_one_Icc :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    (∀ p : OptimalTransport.ArensEellsSpace ℝ,
      Measurable fun w ↦ OptimalTransport.toLipZeroDual ℝ 0 p (dyadicLipZeroMap w)) ∧
      IsBanachFunctionSpace μ₀ (Lp ℝ 1 μ₀) ∧
      IsLatticeLipschitzWith μ₀ 1 (dyadicSuperpositionOp μ₀ (Lp ℝ 1 μ₀)) ∧
      ¬ AEStronglyMeasurable dyadicLipZeroMap μ₀ ∧
      ¬ StronglyMeasurable dyadicLipZeroMap := by
  have _ : Fact ((volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  exact ⟨measurable_toLipZeroDual_dyadicLipZeroMap, inferInstance,
    isLatticeLipschitzWith_dyadicSuperpositionOp _ _,
    not_aestronglyMeasurable_dyadicLipZeroMap, not_stronglyMeasurable_dyadicLipZeroMap⟩

end DyadicWitness
end Counterexamples

end Papers.arxiv_2406_03895
