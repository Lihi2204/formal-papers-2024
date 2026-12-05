module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10170.Preliminaries
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint
public import TauCeti.Analysis.Normed.Module.Dual.Spectrum

import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Operator.ClosedRange

/-!
# Spectral Subsets, Inclusions, and Banach Dual Spectral Identities

This module formalizes under standard Lean axioms the derived spectra, spectral inclusions,
bounded-below characterization of the approximate point spectrum, and Banach dual operator
identities for `arXiv:2402.10170v1`.

## Main declarations

- `surjectiveSpectrum`, `banachLowerSemiFredholmSpectrum`, `banachLowerSemiWeylSpectrum`,
  `upperSemiBrowderSpectrum`, `leftDrazinSpectrum`, `upperSemiBFredholmSpectrum`,
  `upperSemiBWeylSpectrum`, `dualOp`
- `exists_pos_forall_mul_norm_le_iff_injective_and_isClosed_range`,
  `spectrum_eq_approximatePointSpectrum_union_surjectiveSpectrum`,
  `derivedSet_upperSemiFredholmSpectrum_subset_upperSemiBFredholmSpectrum`,
  `upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_nullity_eq_top`
- `nullity_precomp_eq_deficiency`, `deficiency_precomp_eq_nullity`, `extendedIndex_precomp`,
  `isUpperSemiFredholm_dualOp_iff`, `isUpperSemiWeyl_dualOp_iff`,
  `approximatePointSpectrum_dualOp`, `surjectiveSpectrum_dualOp`,
  `upperSemiFredholmSpectrum_dualOp`, `upperSemiWeylSpectrum_dualOp`

## Source correspondence

- `main.tex`, Section 2 (lines 261--280): associated spectra,
  bounded-below characterization of $\mathfrak{S}_a(T)$, and Banach dual operator $T^*$.
- `main.tex`, Section 3 (Corollary 3.6) and Section 4 (Theorem 4.7,
  lines 504--510): Banach dual identities and corrected B-Fredholm spectral decomposition.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Function Module Set Submodule Topology

namespace Papers.arxiv_2402_10170

/-! ### 1. Spectra and Basic Spectral Inclusions -/

section SpectraNoComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The *surjective spectrum* $\mathfrak{S}_s(T) = \{\mu \in \mathbb{C} : \mu I - T \text{ is not
surjective}\}$. -/
def surjectiveSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ Function.Surjective (μ • (1 : X →L[ℂ] X) - T)}
/-- Definitional expansion of `surjectiveSpectrum`. -/
theorem surjectiveSpectrum_def (T : X →L[ℂ] X) :
    surjectiveSpectrum T = {μ : ℂ | ¬ Function.Surjective (μ • (1 : X →L[ℂ] X) - T)} := rfl
/-- Membership characterization of `surjectiveSpectrum`. -/
@[simp, grind =] theorem mem_surjectiveSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ surjectiveSpectrum T ↔ ¬ Function.Surjective (μ • (1 : X →L[ℂ] X) - T) := Iff.rfl
/-- Membership in `surjectiveSpectrum T` written with $T - \mu I$. -/
theorem mem_surjectiveSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ surjectiveSpectrum T ↔ ¬ Function.Surjective (T - μ • (1 : X →L[ℂ] X)) := by
  rw [mem_surjectiveSpectrum_iff, show μ • (1 : X →L[ℂ] X) - T = -(T - μ • (1 : X →L[ℂ] X)) by abel]
  refine not_congr ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (-y); exact ⟨x, neg_inj.mp (by simpa using hx)⟩
  · obtain ⟨x, hx⟩ := h (-y); exact ⟨x, by simpa using congrArg Neg.neg hx⟩

/-- The *Banach lower semi-Fredholm spectrum* $\mathfrak{S}_{lf}(T)$. -/
def banachLowerSemiFredholmSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsBanachLowerSemiFredholm (μ • (1 : X →L[ℂ] X) - T)}
/-- Definitional expansion of `banachLowerSemiFredholmSpectrum`. -/
theorem banachLowerSemiFredholmSpectrum_def (T : X →L[ℂ] X) :
    banachLowerSemiFredholmSpectrum T =
      {μ : ℂ | ¬ IsBanachLowerSemiFredholm (μ • (1 : X →L[ℂ] X) - T)} := rfl
/-- Membership characterization of `banachLowerSemiFredholmSpectrum`. -/
@[simp, grind =] theorem mem_banachLowerSemiFredholmSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ banachLowerSemiFredholmSpectrum T ↔
      ¬ IsBanachLowerSemiFredholm (μ • (1 : X →L[ℂ] X) - T) := Iff.rfl
/-- Membership in `banachLowerSemiFredholmSpectrum T` written with $T - \mu I$. -/
theorem mem_banachLowerSemiFredholmSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ banachLowerSemiFredholmSpectrum T ↔
      ¬ IsBanachLowerSemiFredholm (T - μ • (1 : X →L[ℂ] X)) := by
  rw [mem_banachLowerSemiFredholmSpectrum_iff, isBanachLowerSemiFredholm_smul_one_sub_iff]

/-- The *Banach lower semi-Weyl spectrum* $\mathfrak{S}_{lw}(T)$. -/
def banachLowerSemiWeylSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsBanachLowerSemiWeyl (μ • (1 : X →L[ℂ] X) - T)}
/-- Definitional expansion of `banachLowerSemiWeylSpectrum`. -/
theorem banachLowerSemiWeylSpectrum_def (T : X →L[ℂ] X) :
    banachLowerSemiWeylSpectrum T =
      {μ : ℂ | ¬ IsBanachLowerSemiWeyl (μ • (1 : X →L[ℂ] X) - T)} := rfl
/-- Membership characterization of `banachLowerSemiWeylSpectrum`. -/
@[simp, grind =] theorem mem_banachLowerSemiWeylSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ banachLowerSemiWeylSpectrum T ↔
      ¬ IsBanachLowerSemiWeyl (μ • (1 : X →L[ℂ] X) - T) := Iff.rfl
/-- Membership in `banachLowerSemiWeylSpectrum T` written with $T - \mu I$. -/
theorem mem_banachLowerSemiWeylSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ banachLowerSemiWeylSpectrum T ↔
      ¬ IsBanachLowerSemiWeyl (T - μ • (1 : X →L[ℂ] X)) := by
  rw [mem_banachLowerSemiWeylSpectrum_iff, isBanachLowerSemiWeyl_smul_one_sub_iff]

/-- The *upper semi-Browder spectrum* $\mathfrak{S}_{ub}(T)$. -/
def upperSemiBrowderSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsUpperSemiBrowder (μ • (1 : X →L[ℂ] X) - T)}
/-- Definitional expansion of `upperSemiBrowderSpectrum`. -/
theorem upperSemiBrowderSpectrum_def (T : X →L[ℂ] X) :
    upperSemiBrowderSpectrum T = {μ : ℂ | ¬ IsUpperSemiBrowder (μ • (1 : X →L[ℂ] X) - T)} := rfl
/-- Membership characterization of `upperSemiBrowderSpectrum`. -/
@[simp, grind =] theorem mem_upperSemiBrowderSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ upperSemiBrowderSpectrum T ↔ ¬ IsUpperSemiBrowder (μ • (1 : X →L[ℂ] X) - T) := Iff.rfl
/-- Membership in `upperSemiBrowderSpectrum T` written with $T - \mu I$. -/
theorem mem_upperSemiBrowderSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ upperSemiBrowderSpectrum T ↔ ¬ IsUpperSemiBrowder (T - μ • (1 : X →L[ℂ] X)) := by
  rw [mem_upperSemiBrowderSpectrum_iff, isUpperSemiBrowder_smul_one_sub_iff]

/-- The *left Drazin invertible spectrum* $\mathfrak{S}_{ld}(T)$. -/
def leftDrazinSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsLeftDrazinInvertible (μ • (1 : X →L[ℂ] X) - T)}
/-- Definitional expansion of `leftDrazinSpectrum`. -/
theorem leftDrazinSpectrum_def (T : X →L[ℂ] X) :
    leftDrazinSpectrum T = {μ : ℂ | ¬ IsLeftDrazinInvertible (μ • (1 : X →L[ℂ] X) - T)} := rfl
/-- Membership characterization of `leftDrazinSpectrum`. -/
@[simp, grind =] theorem mem_leftDrazinSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ leftDrazinSpectrum T ↔ ¬ IsLeftDrazinInvertible (μ • (1 : X →L[ℂ] X) - T) := Iff.rfl
/-- Membership in `leftDrazinSpectrum T` written with $T - \mu I$. -/
theorem mem_leftDrazinSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ leftDrazinSpectrum T ↔ ¬ IsLeftDrazinInvertible (T - μ • (1 : X →L[ℂ] X)) := by
  rw [mem_leftDrazinSpectrum_iff, isLeftDrazinInvertible_smul_one_sub_iff]

/-- The *upper semi B-Fredholm spectrum* $\mathfrak{S}_{ubf}(T)$. -/
def upperSemiBFredholmSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsUpperSemiBFredholm (μ • (1 : X →L[ℂ] X) - T)}
/-- Definitional expansion of `upperSemiBFredholmSpectrum`. -/
theorem upperSemiBFredholmSpectrum_def (T : X →L[ℂ] X) :
    upperSemiBFredholmSpectrum T =
      {μ : ℂ | ¬ IsUpperSemiBFredholm (μ • (1 : X →L[ℂ] X) - T)} := rfl
/-- Membership characterization of `upperSemiBFredholmSpectrum`. -/
@[simp, grind =] theorem mem_upperSemiBFredholmSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ upperSemiBFredholmSpectrum T ↔ ¬ IsUpperSemiBFredholm (μ • (1 : X →L[ℂ] X) - T) := Iff.rfl
/-- Membership in `upperSemiBFredholmSpectrum T` written with $T - \mu I$. -/
theorem mem_upperSemiBFredholmSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ upperSemiBFredholmSpectrum T ↔ ¬ IsUpperSemiBFredholm (T - μ • (1 : X →L[ℂ] X)) := by
  rw [mem_upperSemiBFredholmSpectrum_iff, isUpperSemiBFredholm_smul_one_sub_iff]

/-- The *upper semi B-Weyl spectrum* $\mathfrak{S}_{ubw}(T)$. -/
def upperSemiBWeylSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | ¬ IsUpperSemiBWeyl (μ • (1 : X →L[ℂ] X) - T)}
/-- Definitional expansion of `upperSemiBWeylSpectrum`. -/
theorem upperSemiBWeylSpectrum_def (T : X →L[ℂ] X) :
    upperSemiBWeylSpectrum T = {μ : ℂ | ¬ IsUpperSemiBWeyl (μ • (1 : X →L[ℂ] X) - T)} := rfl
/-- Membership characterization of `upperSemiBWeylSpectrum`. -/
@[simp, grind =] theorem mem_upperSemiBWeylSpectrum_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ upperSemiBWeylSpectrum T ↔ ¬ IsUpperSemiBWeyl (μ • (1 : X →L[ℂ] X) - T) := Iff.rfl
/-- Membership in `upperSemiBWeylSpectrum T` written with $T - \mu I$. -/
theorem mem_upperSemiBWeylSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ upperSemiBWeylSpectrum T ↔ ¬ IsUpperSemiBWeyl (T - μ • (1 : X →L[ℂ] X)) := by
  rw [mem_upperSemiBWeylSpectrum_iff, isUpperSemiBWeyl_smul_one_sub_iff]

/-- Inclusion $\mathfrak{S}_{ubf}(T) \subseteq \mathfrak{S}_{ubw}(T)$. -/
theorem upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum (T : X →L[ℂ] X) :
    upperSemiBFredholmSpectrum T ⊆ upperSemiBWeylSpectrum T :=
  fun _ h hBW ↦ h hBW.isUpperSemiBFredholm
/-- Inclusion $\mathfrak{S}_{ubf}(T) \subseteq \mathfrak{S}_{uf}(T)$. -/
theorem upperSemiBFredholmSpectrum_subset_upperSemiFredholmSpectrum (T : X →L[ℂ] X) :
    upperSemiBFredholmSpectrum T ⊆ T.upperSemiFredholmSpectrum ℂ := fun μ h hUF ↦
  h (IsUpperSemiFredholm.isUpperSemiBFredholm
    ((isUpperSemiFredholm_smul_one_sub_iff T μ).mpr hUF))
/-- Inclusion $\mathfrak{S}_{ubw}(T) \subseteq \mathfrak{S}_{uw}(T)$. -/
theorem upperSemiBWeylSpectrum_subset_upperSemiWeylSpectrum (T : X →L[ℂ] X) :
    upperSemiBWeylSpectrum T ⊆ T.upperSemiWeylSpectrum ℂ := fun μ h hUW ↦
  h (IsUpperSemiWeyl.isUpperSemiBWeyl ((isUpperSemiWeyl_smul_one_sub_iff T μ).mpr hUW))
/-- Inclusion $\mathfrak{S}_{uf}(T) \subseteq \mathfrak{S}_{uw}(T)$. -/
theorem upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum (T : X →L[ℂ] X) :
    T.upperSemiFredholmSpectrum ℂ ⊆ T.upperSemiWeylSpectrum ℂ :=
  T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum
/-- Inclusion $\mathfrak{S}_{uw}(T) \subseteq \mathfrak{S}_{ub}(T)$. -/
theorem upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum (T : X →L[ℂ] X) :
    T.upperSemiWeylSpectrum ℂ ⊆ upperSemiBrowderSpectrum T := fun μ h hUB ↦ by
  rw [mem_upperSemiWeylSpectrum_iff_smul_one_sub] at h; exact h hUB.isUpperSemiWeyl
/-- Inclusion $\mathfrak{S}_{lf}(T) \subseteq \mathfrak{S}_{lw}(T)$. -/
theorem banachLowerSemiFredholmSpectrum_subset_banachLowerSemiWeylSpectrum (T : X →L[ℂ] X) :
    banachLowerSemiFredholmSpectrum T ⊆ banachLowerSemiWeylSpectrum T :=
  fun _ h hLW ↦ h hLW.isBanachLowerSemiFredholm
/-- Inclusion $\mathfrak{S}_{lw}(T) \subseteq \mathfrak{S}_s(T)$. -/
theorem banachLowerSemiWeylSpectrum_subset_surjectiveSpectrum (T : X →L[ℂ] X) :
    banachLowerSemiWeylSpectrum T ⊆ surjectiveSpectrum T := by
  intro μ hLW; by_contra hnot; rw [mem_surjectiveSpectrum_iff, not_not] at hnot
  have hdef0 : (μ • (1 : X →L[ℂ] X) - T).deficiency = 0 :=
    (ContinuousLinearMap.deficiency_eq_zero_iff _).mpr (LinearMap.range_eq_top.mpr hnot)
  exact hLW ((isBanachLowerSemiWeyl_iff_deficiency_lt_top_and_le_nullity _).mpr
    ⟨hdef0 ▸ ENat.natCast_lt_top 0, hdef0 ▸ zero_le⟩)

/-- The Banach dual (transpose) operator $T^* \colon X^* \to_L X^*$ acting on `StrongDual ℂ X` by
$(T^* f)(x) = f(T x)$. -/
def dualOp (T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
  ContinuousLinearMap.precomp ℂ T
/-- Definitional expansion of `dualOp`. -/
theorem dualOp_def (T : X →L[ℂ] X) : dualOp T = ContinuousLinearMap.precomp ℂ T := rfl
/-- Pointwise action $(T^* f)(x) = f(T x)$ of `dualOp`. -/
@[simp, grind =] theorem dualOp_apply (T : X →L[ℂ] X) (f : StrongDual ℂ X) (x : X) :
    dualOp T f x = f (T x) := rfl
private lemma dualOp_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    μ • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) - dualOp T =
      dualOp (μ • (1 : X →L[ℂ] X) - T) := by ext f x; simp

end SpectraNoComplete

/-! ### 2. Banach-Space Spectral Inclusions and Decompositions -/

section BoundedBelowBanach

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Between Banach spaces, a bounded linear operator is bounded below iff it is injective and has
closed range. -/
theorem exists_pos_forall_mul_norm_le_iff_injective_and_isClosed_range (A : X →L[ℂ] Y) :
    (∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ≤ ‖A x‖) ↔
      Function.Injective A ∧ IsClosed (A.range : Set Y) := by
  refine ⟨fun ⟨c, hc, hbound⟩ ↦ ⟨?_, ?_⟩, fun ⟨hinj, hclosed⟩ ↦ ?_⟩
  · exact A.injective_of_forall_norm_le (M := c⁻¹) fun x ↦ (le_inv_mul_iff₀ hc).mpr (hbound x)
  · have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) A :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le)]
        exact (le_inv_mul_iff₀ hc).mpr (hbound (x - y))
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      hanti.isClosed_range A.uniformContinuous
  · obtain ⟨K, hK⟩ := A.antilipschitz_of_injective_of_isClosed_range hinj
      (by simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hclosed)
    let M : ℝ := (K : ℝ) + 1; have hM : 0 < M := by positivity
    refine ⟨M⁻¹, inv_pos.mpr hM, fun x ↦ (le_inv_mul_iff₀ (inv_pos.mpr hM)).mp ?_⟩
    rw [inv_inv]; have hx := hK.le_mul_dist x 0; simp only [dist_zero_right, map_zero] at hx
    exact hx.trans (by dsimp [M]; nlinarith [norm_nonneg (A x)])

end BoundedBelowBanach

section SpectralInclusionsBanach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- On a Banach space, $\mu \notin \mathfrak{S}_a(T)$ iff $\mu I - T$ is injective with closed
range. -/
theorem notMem_approximatePointSpectrum_iff_injective_and_isClosed_range
    (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∉ T.approximatePointSpectrum ↔
      Function.Injective (μ • (1 : X →L[ℂ] X) - T) ∧
        IsClosed ((μ • (1 : X →L[ℂ] X) - T).range : Set X) :=
  (notMem_approximatePointSpectrum_iff_smul_one_sub T μ).trans
    (exists_pos_forall_mul_norm_le_iff_injective_and_isClosed_range _)
/-- Variant of `notMem_approximatePointSpectrum_iff_injective_and_isClosed_range` written with
$T - \mu I$. -/
theorem notMem_approximatePointSpectrum_iff_injective_and_isClosed_range_sub
    (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∉ T.approximatePointSpectrum ↔
      Function.Injective (T - μ • (1 : X →L[ℂ] X)) ∧
        IsClosed ((T - μ • (1 : X →L[ℂ] X)).range : Set X) :=
  (notMem_approximatePointSpectrum_iff_sub_smul_one T μ).trans
    (exists_pos_forall_mul_norm_le_iff_injective_and_isClosed_range _)
/-- Decomposition $\mathfrak{S}(T) = \mathfrak{S}_a(T) \cup \mathfrak{S}_s(T)$. -/
theorem spectrum_eq_approximatePointSpectrum_union_surjectiveSpectrum (T : X →L[ℂ] X) :
    spectrum ℂ T = T.approximatePointSpectrum ∪ surjectiveSpectrum T := by
  ext μ
  rw [Set.mem_union, ← not_iff_not, not_or, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    not_not, mem_surjectiveSpectrum_iff, not_not,
    notMem_approximatePointSpectrum_iff_injective_and_isClosed_range,
    ContinuousLinearMap.isUnit_iff_bijective, Function.Bijective]
  exact ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨⟨hinj, (LinearMap.range_eq_top.mpr hsurj) ▸ isClosed_univ⟩, hsurj⟩,
    fun ⟨⟨hinj, _⟩, hsurj⟩ ↦ ⟨hinj, hsurj⟩⟩
/-- The surjective spectrum is contained in the spectrum. -/
theorem surjectiveSpectrum_subset_spectrum (T : X →L[ℂ] X) :
    surjectiveSpectrum T ⊆ spectrum ℂ T := by
  rw [spectrum_eq_approximatePointSpectrum_union_surjectiveSpectrum]; exact Set.subset_union_right
/-- Inclusion $\mathfrak{S}_{ub}(T) \subseteq \mathfrak{S}_a(T)$. -/
theorem upperSemiBrowderSpectrum_subset_approximatePointSpectrum (T : X →L[ℂ] X) :
    upperSemiBrowderSpectrum T ⊆ T.approximatePointSpectrum := by
  intro μ hUB; by_contra hnot
  obtain ⟨hinj, hcl⟩ := (notMem_approximatePointSpectrum_iff_injective_and_isClosed_range T μ).mp
    hnot
  have hker : (μ • (1 : X →L[ℂ] X) - T).ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hfin : FiniteDimensional ℂ (μ • (1 : X →L[ℂ] X) - T).ker := by rw [hker]; infer_instance
  have hasc0 : Module.End.ascent ((μ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) = 0 :=
    (Module.End.ascent_eq_zero_iff _).mpr hker
  exact hUB ⟨.of_isClosed_range_of_finite_ker _ hcl hfin,
    (Module.End.ascent_lt_top_iff _).mp (hasc0 ▸ ENat.natCast_lt_top 0)⟩
/-- Inclusion $\mathfrak{S}_{uw}(T) \subseteq \mathfrak{S}_a(T)$. -/
theorem upperSemiWeylSpectrum_subset_approximatePointSpectrum (T : X →L[ℂ] X) :
    T.upperSemiWeylSpectrum ℂ ⊆ T.approximatePointSpectrum :=
  (upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum T).trans
    (upperSemiBrowderSpectrum_subset_approximatePointSpectrum T)
/-- Inclusion $\mathfrak{S}_{uf}(T) \subseteq \mathfrak{S}_a(T)$. -/
theorem upperSemiFredholmSpectrum_subset_approximatePointSpectrum (T : X →L[ℂ] X) :
    T.upperSemiFredholmSpectrum ℂ ⊆ T.approximatePointSpectrum :=
  (upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum T).trans
    (upperSemiWeylSpectrum_subset_approximatePointSpectrum T)
/-- Inclusion $\mathfrak{S}_{ld}(T) \subseteq \mathfrak{S}_{ub}(T)$. -/
theorem leftDrazinSpectrum_subset_upperSemiBrowderSpectrum (T : X →L[ℂ] X) :
    leftDrazinSpectrum T ⊆ upperSemiBrowderSpectrum T :=
  fun _ h hUB ↦ h hUB.isLeftDrazinInvertible

/-- Accumulation points of $\mathfrak{S}_{uf}(T)$ lie in $\mathfrak{S}_{ubf}(T)$. -/
theorem derivedSet_upperSemiFredholmSpectrum_subset_upperSemiBFredholmSpectrum (T : X →L[ℂ] X) :
    derivedSet (T.upperSemiFredholmSpectrum ℂ) ⊆ upperSemiBFredholmSpectrum T := by
  intro μ₀ hacc; by_contra hnot
  rw [mem_upperSemiBFredholmSpectrum_iff_sub_smul_one, not_not] at hnot
  obtain ⟨n, hc, hAn⟩ := hnot
  obtain ⟨ε, hε, hball⟩ :=
    IsUpperSemiBFredholm.exists_pos_punctured_isUpperSemiFredholm_and_extendedIndex_eq hc hAn
  obtain ⟨μ, hμ_mem, hpos, hlt⟩ := exists_mem_of_mem_derivedSet hacc hε
  exact hμ_mem ((show T - μ • (1 : X →L[ℂ] X) =
    (T - μ₀ • (1 : X →L[ℂ] X)) - (μ - μ₀) • (1 : X →L[ℂ] X) by rw [sub_smul]; abel) ▸
    (hball (μ - μ₀) hpos hlt).1)

/-- Accumulation points of $\mathfrak{S}_{uw}(T)$ lie in $\mathfrak{S}_{ubw}(T)$. -/
theorem derivedSet_upperSemiWeylSpectrum_subset_upperSemiBWeylSpectrum (T : X →L[ℂ] X) :
    derivedSet (T.upperSemiWeylSpectrum ℂ) ⊆ upperSemiBWeylSpectrum T := by
  intro μ₀ hacc; by_contra hnot
  rw [mem_upperSemiBWeylSpectrum_iff_sub_smul_one, not_not] at hnot
  obtain ⟨n, hc, hAn⟩ := hnot
  obtain ⟨ε, hε, hball⟩ :=
    IsUpperSemiBFredholm.exists_pos_punctured_isUpperSemiFredholm_and_extendedIndex_eq hc hAn.1
  obtain ⟨μ, hμ_mem, hpos, hlt⟩ := exists_mem_of_mem_derivedSet hacc hε
  obtain ⟨hup, hidx⟩ := hball (μ - μ₀) hpos hlt
  exact hμ_mem ((show T - μ • (1 : X →L[ℂ] X) =
    (T - μ₀ • (1 : X →L[ℂ] X)) - (μ - μ₀) • (1 : X →L[ℂ] X) by rw [sub_smul]; abel) ▸
    ⟨hup, hidx.trans_le hAn.2⟩)

/-- Decomposition $\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ubf}(T) \cup \{\mu : \alpha(\mu I - T) =
\infty\}$. -/
theorem upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_nullity_eq_top
    (T : X →L[ℂ] X) :
    T.upperSemiFredholmSpectrum ℂ =
      upperSemiBFredholmSpectrum T ∪ {μ : ℂ | (μ • (1 : X →L[ℂ] X) - T).nullity = ⊤} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (Set.union_subset
    (upperSemiBFredholmSpectrum_subset_upperSemiFredholmSpectrum T) fun μ htop ↦ ?_)
  · rw [Set.mem_union, or_iff_not_imp_left]; intro hnotBF
    rw [mem_upperSemiBFredholmSpectrum_iff, not_not] at hnotBF
    rw [Set.mem_ofPred_eq, ← not_lt_top_iff]
    exact fun hlt ↦ (mem_upperSemiFredholmSpectrum_iff_smul_one_sub T μ).mp hμ
      (hnotBF.isUpperSemiFredholm_of_nullity_lt_top hlt)
  · rw [mem_upperSemiFredholmSpectrum_iff_smul_one_sub]
    exact fun hup ↦ ((ContinuousLinearMap.nullity_eq_top_iff _).mp htop) hup.finite_ker

/-- Decomposition $\mathfrak{S}_{uw}(T) = \mathfrak{S}_{ubw}(T) \cup \{\mu : \alpha(\mu I - T) =
\infty\}$. -/
theorem upperSemiWeylSpectrum_eq_upperSemiBWeylSpectrum_union_nullity_eq_top (T : X →L[ℂ] X) :
    T.upperSemiWeylSpectrum ℂ =
      upperSemiBWeylSpectrum T ∪ {μ : ℂ | (μ • (1 : X →L[ℂ] X) - T).nullity = ⊤} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (Set.union_subset
    (upperSemiBWeylSpectrum_subset_upperSemiWeylSpectrum T) fun μ htop ↦ ?_)
  · rw [Set.mem_union, or_iff_not_imp_left]; intro hnotBW
    rw [mem_upperSemiBWeylSpectrum_iff, not_not] at hnotBW
    rw [Set.mem_ofPred_eq, ← not_lt_top_iff]
    exact fun hlt ↦ (mem_upperSemiWeylSpectrum_iff_smul_one_sub T μ).mp hμ
      (IsUpperSemiFredholm.isUpperSemiWeyl_of_isUpperSemiBWeyl
        (hnotBW.isUpperSemiBFredholm.isUpperSemiFredholm_of_nullity_lt_top hlt) hnotBW)
  · exact upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum T <|
      upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_nullity_eq_top T ▸ Or.inr htop

end SpectralInclusionsBanach

/-! ### 3. Banach Dual Defect, Index, and Spectral Identities -/

section BanachDualPrecomp

private lemma not_finite_strongDual_of_not_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (hV : ¬ FiniteDimensional ℂ V) :
    ¬ Module.Finite ℂ (StrongDual ℂ V) := fun hfin ↦ by
  have : Module.Finite ℂ (StrongDual ℂ V) := hfin
  let φ : V →ₗ[ℂ] Module.Dual ℂ (StrongDual ℂ V) :=
    { toFun := fun v ↦ { toFun := fun f ↦ f v, map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun _ _ ↦ rfl }
      map_add' := fun u v ↦ LinearMap.ext fun f ↦ map_add f u v
      map_smul' := fun c v ↦ LinearMap.ext fun f ↦ map_smul f c v }
  exact hV <| Module.Finite.of_injective φ fun x y hxy ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun f ↦ LinearMap.congr_fun hxy f

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- For a closed-range operator $A \colon X \to_L Y$ between complex normed spaces,
$\alpha(A^*) = \beta(A)$. -/
theorem nullity_precomp_eq_deficiency (A : X →L[ℂ] Y) (hc : IsClosed (A.range : Set Y)) :
    (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).nullity =
      A.deficiency := by
  let A' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ A
  by_cases hcofg : A.range.CoFG
  · have : FiniteDimensional ℂ (Y ⧸ A.range) := hcofg
    have hfinA' : FiniteDimensional ℂ A'.ker :=
      ((A.kerPrecompEquivKerDualMap hc).trans
        (A : X →ₗ[ℂ] Y).kerDualMapEquiv).symm.finiteDimensional
    rw [A'.nullity_def, A.deficiency_def,
      ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hfinA').ne,
      ← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hcofg).ne,
      LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
    exact congrArg Nat.cast (A.finrank_ker_precomp_eq_finrank_quotient_range hc)
  · have hinfA' : ¬ FiniteDimensional ℂ A'.ker := fun hfin ↦ by
      have := hfin; have : IsClosed (A.range : Set Y) := hc
      exact not_finite_strongDual_of_not_finiteDimensional hcofg <| Module.Finite.equiv
        ((A.range.quotientDualEquivAnnihilator.toLinearEquiv.trans
          (LinearEquiv.ofEq _ _ A.ker_precomp_eq_orthogonalBilin_range.symm)).symm)
    rw [(A'.nullity_eq_top_iff).mpr hinfA', (A.deficiency_eq_top_iff).mpr hcofg]

variable [CompleteSpace X] [CompleteSpace Y]

private def cokerPrecompEquivStrongDualKer (A : X →L[ℂ] Y) (hc : IsClosed (A.range : Set Y)) :
    (StrongDual ℂ X ⧸
      (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range) ≃ₗ[ℂ]
    StrongDual ℂ A.ker := by
  let res : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ A.ker :=
    (ContinuousLinearMap.precomp ℂ A.ker.subtypeL :
      StrongDual ℂ X →L[ℂ] StrongDual ℂ A.ker).toLinearMap
  have hsurj : Function.Surjective res := fun g ↦ by
    obtain ⟨G, hG, -⟩ := exists_extension_norm_eq A.ker g
    exact ⟨G, ContinuousLinearMap.ext fun x ↦ hG x⟩
  have hker : LinearMap.ker res =
      (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range := by
    rw [A.range_precomp_eq_orthogonalBilin_ker hc]; ext f
    simp only [LinearMap.mem_ker, res, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.ext_iff,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply,
      Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply, Subtype.forall]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective res hsurj)

/-- For a closed-range operator $A \colon X \to_L Y$ between complex Banach spaces,
$\beta(A^*) = \alpha(A)$. -/
theorem deficiency_precomp_eq_nullity (A : X →L[ℂ] Y) (hc : IsClosed (A.range : Set Y)) :
    (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).deficiency =
      A.nullity := by
  let A' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ A
  let e := cokerPrecompEquivStrongDualKer A hc
  by_cases hker : FiniteDimensional ℂ A.ker
  · have : FiniteDimensional ℂ A.ker := hker
    let eDual : StrongDual ℂ A.ker ≃ₗ[ℂ] Module.Dual ℂ A.ker :=
      LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℂ)
        ⟨fun _ _ h ↦ ContinuousLinearMap.coe_injective h, fun φ ↦ ⟨φ.toContinuousLinearMap, rfl⟩⟩
    have hcofg' : A'.range.CoFG := (e.trans eDual).symm.finiteDimensional
    have : FiniteDimensional ℂ (StrongDual ℂ X ⧸ A'.range) := hcofg'
    rw [A'.deficiency_def, A.nullity_def,
      ← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hcofg').ne,
      ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hker).ne,
      LinearMap.toNat_deficiency_eq_finrank, LinearMap.toNat_nullity_eq_finrank]
    exact congrArg Nat.cast ((e.trans eDual).finrank_eq.trans Subspace.dual_finrank_eq)
  · have hcofg' : ¬ A'.range.CoFG := fun hfin ↦ by
      have := hfin; exact not_finite_strongDual_of_not_finiteDimensional hker e.finiteDimensional
    rw [(A'.deficiency_eq_top_iff).mpr hcofg', (A.nullity_eq_top_iff).mpr hker]

/-- For a closed-range operator $A \colon X \to_L Y$ between complex Banach spaces,
$\mathrm{ind}(A^*) = -\mathrm{ind}(A)$. -/
theorem extendedIndex_precomp (A : X →L[ℂ] Y) (hc : IsClosed (A.range : Set Y)) :
    (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).extendedIndex =
      -A.extendedIndex := by
  classical
  let A' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ A
  have hker_iff : FiniteDimensional ℂ A'.ker ↔ A.range.CoFG := by
    rw [← A'.nullity_lt_top_iff, nullity_precomp_eq_deficiency A hc, A.deficiency_lt_top_iff]
  have hcoker_iff : A'.range.CoFG ↔ FiniteDimensional ℂ A.ker := by
    rw [← A'.deficiency_lt_top_iff, deficiency_precomp_eq_nullity A hc, A.nullity_lt_top_iff]
  by_cases hk : FiniteDimensional ℂ A.ker <;> by_cases hcofg : A.range.CoFG
  · have hfred : A.IsFredholm := .of_finite_ker_coker A hk hcofg
    rw [A.extendedIndex_of_isFredholm hfred, A'.extendedIndex_of_isFredholm hfred.precomp,
      ContinuousLinearMap.index_precomp hfred]; push_cast; rfl
  · rw [(A.extendedIndex_eq_bot_iff).mpr ⟨hk, hcofg⟩,
      (A'.extendedIndex_eq_top_iff).mpr ⟨mt hker_iff.mp hcofg, hcoker_iff.mpr hk⟩, EReal.neg_bot]
  · rw [(A.extendedIndex_eq_top_iff).mpr ⟨hk, hcofg⟩,
      (A'.extendedIndex_eq_bot_iff).mpr ⟨hker_iff.mpr hcofg, mt hcoker_iff.mp hk⟩, EReal.neg_top]
  · rw [A'.extendedIndex_def, A.extendedIndex_def, ite_eq_right (mt hker_iff.mp hcofg),
      ite_eq_right (mt hcoker_iff.mp hk), ite_eq_right hk, ite_eq_right hcofg, neg_zero]

/-- Banach transpose duality: $A^* \in \Phi_+(Y^*, X^*) \iff \beta(A) < \infty$. -/
theorem isUpperSemiFredholm_precomp_iff (A : X →L[ℂ] Y) :
    (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).IsUpperSemiFredholm ↔
      IsBanachLowerSemiFredholm A := by
  let A' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ A
  rw [A'.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker, isBanachLowerSemiFredholm_iff]
  refine ⟨fun ⟨hcl', hk'⟩ ↦ ?_, fun hdef ↦ ?_⟩
  · rw [← nullity_precomp_eq_deficiency A (A.isClosed_range_precomp_iff.mp hcl')]
    exact A'.nullity_lt_top_iff.mpr hk'
  · have hc : IsClosed (A.range : Set Y) := IsBanachLowerSemiFredholm.isClosed_range hdef
    refine ⟨A.isClosed_range_precomp_iff.mpr hc, A'.nullity_lt_top_iff.mp ?_⟩
    rwa [nullity_precomp_eq_deficiency A hc]

/-- Banach transpose duality: $A^*$ is upper semi-Weyl iff $A$ is Banach lower semi-Weyl. -/
theorem isUpperSemiWeyl_precomp_iff (A : X →L[ℂ] Y) :
    (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).IsUpperSemiWeyl ↔
      IsBanachLowerSemiWeyl A := by
  rw [ContinuousLinearMap.isUpperSemiWeyl_iff, isBanachLowerSemiWeyl_iff,
    isUpperSemiFredholm_precomp_iff]
  refine and_congr_right fun hA ↦ ?_
  rw [extendedIndex_precomp A hA.isClosed_range, EReal.neg_le_zero]

private lemma injective_and_isClosed_range_precomp_iff (A : X →L[ℂ] Y) :
    (Function.Injective (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) ∧
      IsClosed ((ContinuousLinearMap.precomp ℂ A :
        StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).range : Set (StrongDual ℂ X))) ↔
      Function.Surjective A := by
  let A' : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp ℂ A
  refine ⟨fun ⟨hinj, hcl⟩ ↦ ?_, fun hsurj ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨K, hK⟩ := A'.antilipschitz_of_injective_of_isClosed_range hinj
      (by simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hcl)
    exact A.surjective_of_norm_le_norm_comp fun g ↦ by
      simpa [A', dist_zero_right] using hK.le_mul_dist g 0
  · intro f g hfg; ext y; obtain ⟨x, rfl⟩ := hsurj y; exact DFunLike.congr_fun hfg x
  · exact A.isClosed_range_precomp_iff.mpr ((LinearMap.range_eq_top.mpr hsurj) ▸ isClosed_univ)

private lemma surjective_precomp_iff_injective_and_isClosed_range (A : X →L[ℂ] Y) :
    Function.Surjective (ContinuousLinearMap.precomp ℂ A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) ↔
      Function.Injective A ∧ IsClosed (A.range : Set Y) := by
  refine ⟨fun hsurj ↦ ⟨?_, ?_⟩, fun ⟨hinj, hcl⟩ f ↦ ?_⟩
  · refine (injective_iff_map_eq_zero A).mpr fun x hx ↦
      (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℂ) x).mpr fun f ↦ ?_
    obtain ⟨g, rfl⟩ := hsurj f; simp [hx]
  · exact A.isClosed_range_precomp_iff.mp ((LinearMap.range_eq_top.mpr hsurj) ▸ isClosed_univ)
  · have hmem : f ∈ A.ker.orthogonalBilin (topDualPairing ℂ X).flip := by
      rw [LinearMap.ker_eq_bot.mpr hinj]; intro x hx; rw [Submodule.mem_bot] at hx; simp [hx]
    rwa [← A.range_precomp_eq_orthogonalBilin_ker hcl] at hmem

end BanachDualPrecomp

section BanachDual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For a closed-range endomorphism $T \in \mathcal{L}(X)$, $\alpha(T^*) = \beta(T)$. -/
theorem nullity_dualOp_eq_deficiency (T : X →L[ℂ] X) (hc : IsClosed (T.range : Set X)) :
    (dualOp T).nullity = T.deficiency := nullity_precomp_eq_deficiency T hc

variable [CompleteSpace X]

/-- For a closed-range endomorphism $T \in \mathcal{L}(X)$, $\beta(T^*) = \alpha(T)$. -/
theorem deficiency_dualOp_eq_nullity (T : X →L[ℂ] X) (hc : IsClosed (T.range : Set X)) :
    (dualOp T).deficiency = T.nullity := deficiency_precomp_eq_nullity T hc
/-- Endomorphism transpose duality: $T^* \in \Phi_+(X^*) \iff \beta(T) < \infty$. -/
theorem isUpperSemiFredholm_dualOp_iff (T : X →L[ℂ] X) :
    (dualOp T).IsUpperSemiFredholm ↔ IsBanachLowerSemiFredholm T :=
  isUpperSemiFredholm_precomp_iff T
/-- Endomorphism transpose duality: $T^*$ is upper semi-Weyl iff $T$ is Banach lower semi-Weyl. -/
theorem isUpperSemiWeyl_dualOp_iff (T : X →L[ℂ] X) :
    (dualOp T).IsUpperSemiWeyl ↔ IsBanachLowerSemiWeyl T :=
  isUpperSemiWeyl_precomp_iff T
/-- For a closed-range endomorphism $T \in \mathcal{L}(X)$,
$\mathrm{ind}(T^*) = -\mathrm{ind}(T)$. -/
theorem extendedIndex_dualOp (T : X →L[ℂ] X) (hc : IsClosed (T.range : Set X)) :
    (dualOp T).extendedIndex = -T.extendedIndex := extendedIndex_precomp T hc
/-- $\mathfrak{S}(T^*) = \mathfrak{S}(T)$. -/
@[simp, grind =] theorem spectrum_dualOp (T : X →L[ℂ] X) :
    spectrum ℂ (dualOp T) = spectrum ℂ T := T.spectrum_precomp
/-- $\mathfrak{S}_a(T^*) = \mathfrak{S}_s(T)$. -/
@[simp, grind =] theorem approximatePointSpectrum_dualOp (T : X →L[ℂ] X) :
    (dualOp T).approximatePointSpectrum = surjectiveSpectrum T := by
  ext μ
  rw [← not_iff_not, notMem_approximatePointSpectrum_iff_injective_and_isClosed_range,
    mem_surjectiveSpectrum_iff, not_not, dualOp_smul_one_sub, dualOp_def,
    injective_and_isClosed_range_precomp_iff]
/-- $\mathfrak{S}_s(T^*) = \mathfrak{S}_a(T)$. -/
@[simp, grind =] theorem surjectiveSpectrum_dualOp (T : X →L[ℂ] X) :
    surjectiveSpectrum (dualOp T) = T.approximatePointSpectrum := by
  ext μ
  rw [← not_iff_not, mem_surjectiveSpectrum_iff, not_not,
    notMem_approximatePointSpectrum_iff_injective_and_isClosed_range, dualOp_smul_one_sub,
    dualOp_def, surjective_precomp_iff_injective_and_isClosed_range]
/-- $\mathfrak{S}_{uf}(T^*) = \mathfrak{S}_{lf}(T)$. -/
@[simp, grind =] theorem upperSemiFredholmSpectrum_dualOp (T : X →L[ℂ] X) :
    (dualOp T).upperSemiFredholmSpectrum ℂ = banachLowerSemiFredholmSpectrum T := by
  ext μ
  rw [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, mem_banachLowerSemiFredholmSpectrum_iff,
    dualOp_smul_one_sub, isUpperSemiFredholm_dualOp_iff]
/-- $\mathfrak{S}_{uw}(T^*) = \mathfrak{S}_{lw}(T)$. -/
@[simp, grind =] theorem upperSemiWeylSpectrum_dualOp (T : X →L[ℂ] X) :
    (dualOp T).upperSemiWeylSpectrum ℂ = banachLowerSemiWeylSpectrum T := by
  ext μ
  rw [mem_upperSemiWeylSpectrum_iff_smul_one_sub, mem_banachLowerSemiWeylSpectrum_iff,
    dualOp_smul_one_sub, isUpperSemiWeyl_dualOp_iff]

/-- The upper semi-Fredholm spectrum $\mathfrak{S}_{uf}(T)$ is closed in $\mathbb{C}$. -/
theorem isClosed_upperSemiFredholmSpectrum (T : X →L[ℂ] X) :
    IsClosed (T.upperSemiFredholmSpectrum ℂ) := by
  change IsClosed ((fun μ : ℂ ↦ T - μ • (1 : X →L[ℂ] X)) ⁻¹'
    {A : X →L[ℂ] X | A.IsUpperSemiFredholm}ᶜ)
  exact ContinuousLinearMap.isOpen_setOf_isUpperSemiFredholm.isClosed_compl.preimage
    (by fun_prop)

/-- The upper semi-Weyl spectrum $\mathfrak{S}_{uw}(T)$ is closed in $\mathbb{C}$. -/
theorem isClosed_upperSemiWeylSpectrum (T : X →L[ℂ] X) :
    IsClosed (T.upperSemiWeylSpectrum ℂ) := by
  have hopen : IsOpen {A : X →L[ℂ] X | A.IsUpperSemiWeyl} :=
    Metric.isOpen_iff.mpr fun A hA ↦
      let ⟨ε, hε, hball⟩ := hA.1.exists_pos_norm_sub_lt
      ⟨ε, hε, fun B hB ↦
        let ⟨hBup, _, hBidx⟩ := hball B (by simpa [dist_eq_norm] using hB)
        ⟨hBup, hBidx.trans_le hA.2⟩⟩
  change IsClosed ((fun μ : ℂ ↦ T - μ • (1 : X →L[ℂ] X)) ⁻¹' {A : X →L[ℂ] X | A.IsUpperSemiWeyl}ᶜ)
  exact hopen.isClosed_compl.preimage (by fun_prop)

/-- The surjective spectrum $\mathfrak{S}_s(T)$ is closed in $\mathbb{C}$. -/
theorem isClosed_surjectiveSpectrum (T : X →L[ℂ] X) : IsClosed (surjectiveSpectrum T) := by
  rw [← approximatePointSpectrum_dualOp]
  exact ContinuousLinearMap.isClosed_approximatePointSpectrum _

/-- The Banach lower semi-Fredholm spectrum $\mathfrak{S}_{lf}(T)$ is closed in $\mathbb{C}$. -/
theorem isClosed_banachLowerSemiFredholmSpectrum (T : X →L[ℂ] X) :
    IsClosed (banachLowerSemiFredholmSpectrum T) := by
  rw [← upperSemiFredholmSpectrum_dualOp]
  exact isClosed_upperSemiFredholmSpectrum _

end BanachDual

end Papers.arxiv_2402_10170
