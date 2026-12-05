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

public import PaperLib.Algebra.Module.AscentDescent
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import Mathlib.Topology.DerivedSet
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Analysis.Normed.Operator.ClosedRange

/-!
# Preliminaries on Semi-Fredholm, Semi-Browder, and B-Fredholm Operators and Spectra

This module formalizes under standard Lean axioms the operator classes, spectral subsets, Banach
duality identities, and B-Fredholm perturbation theory underlying property $(E_A)$ in
`arXiv:2402.10170v1`.

## Main declarations

- `isolatedPoints`, `IsBanachLowerSemiFredholm`, `IsBanachLowerSemiWeyl`, `IsUpperSemiBrowder`,
  `IsLowerSemiBrowder`, `IsLeftDrazinInvertible`, `rangePowRestrict`
- `IsBFredholm`, `IsUpperSemiBFredholm`, `IsLowerSemiBFredholm`, `IsBWeyl`, `IsUpperSemiBWeyl`,
  `IsLowerSemiBWeyl`
- `IsUpperSemiBFredholm.isUpperSemiFredholm_of_nullity_lt_top`,
  `IsUpperSemiFredholm.extendedIndex_rangePowRestrict`,
  `IsUpperSemiBFredholm.exists_pos_punctured_isUpperSemiFredholm_and_extendedIndex_eq`

## Source correspondence

- `main.tex`, Section 2 (lines 244--280): accumulation and isolated
  points, nullity, deficiency, ascent, descent, operator classes (i)--(vi), and associated spectra.
- `main.tex`, Section 3 (Lemma 3.8, lines 403--412) and Section 4
  (Theorem 4.7, lines 504--510): Grabiner--Berkani punctured-disc stability (`\cite[Theorem
  1.117]{Aiena}`), Berkani index invariance on $\Phi_+$, and B-Fredholm spectral inclusions.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Function Module Set Submodule Topology
open scoped NNReal

namespace Papers.arxiv_2402_10170

/-! ### 1. Isolated Points and Shift Sign Symmetry -/

section IsolatedAndSignSymmetry

/-- The set $\mathrm{iso}(S) = S \setminus \mathrm{Acc}(S)$ of isolated points of $S$. -/
def isolatedPoints (S : Set ℂ) : Set ℂ := S \ derivedSet S
/-- Definitional expansion of `isolatedPoints`. -/
theorem isolatedPoints_def (S : Set ℂ) : isolatedPoints S = S \ derivedSet S := rfl
/-- Membership in `isolatedPoints S`: a point lies in $S$ and is not an accumulation point. -/
@[simp, grind =] theorem mem_isolatedPoints_iff {S : Set ℂ} {μ : ℂ} :
    μ ∈ isolatedPoints S ↔ μ ∈ S ∧ μ ∉ derivedSet S := Iff.rfl
/-- Every isolated point of $S$ belongs to $S$. -/
theorem isolatedPoints_subset (S : Set ℂ) : isolatedPoints S ⊆ S := Set.sdiff_subset
/-- The isolated points and accumulation points of $S$ are disjoint. -/
theorem disjoint_isolatedPoints_derivedSet (S : Set ℂ) :
    Disjoint (isolatedPoints S) (derivedSet S) := Set.disjoint_sdiff_left
/-- Closed subsets $S \subseteq \mathbb{C}$ decompose as $\mathrm{iso}(S) \cup \mathrm{Acc}(S)$. -/
theorem eq_isolatedPoints_union_derivedSet_of_isClosed {S : Set ℂ} (hS : IsClosed S) :
    S = isolatedPoints S ∪ derivedSet S :=
  (Set.sdiff_union_of_subset ((isClosed_iff_derivedSet_subset S).mp hS)).symm

/-- Every accumulation point $\mu_0 \in \mathrm{Acc}(S)$ has an element of $S$ within any
positive radius $\varepsilon$. -/
lemma exists_mem_of_mem_derivedSet {S : Set ℂ} {μ₀ : ℂ}
    (h : μ₀ ∈ derivedSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ S, 0 < ‖μ - μ₀‖ ∧ ‖μ - μ₀‖ < ε := by
  rw [mem_derivedSet] at h
  obtain ⟨μ, ⟨hμ_ne, hμ_ball⟩, hμS⟩ := h.nonempty_of_mem (Filter.inter_mem_inf
    (inter_mem_nhdsWithin ({μ₀}ᶜ : Set ℂ) (Metric.ball_mem_nhds μ₀ hε)) (mem_principal_self S))
  exact ⟨μ, hμS, norm_sub_pos_iff.mpr hμ_ne,
    by simpa [Metric.mem_ball, dist_eq_norm] using hμ_ball⟩

/-- Metric characterization of non-membership in `derivedSet S`. -/
theorem notMem_derivedSet_iff_exists_pos {S : Set ℂ} {μ₀ : ℂ} :
    μ₀ ∉ derivedSet S ↔ ∃ ε > 0, ∀ μ : ℂ, 0 < ‖μ - μ₀‖ → ‖μ - μ₀‖ < ε → μ ∉ S := by
  refine ⟨fun hnot ↦ ?_, fun ⟨ε, hε, hall⟩ hmem ↦ ?_⟩
  · rw [mem_derivedSet, AccPt, (nhdsWithin_basis_open μ₀ {μ₀}ᶜ).inf_principal_neBot_iff] at hnot
    push Not at hnot; obtain ⟨U, ⟨hμ₀U, hUopen⟩, hemp⟩ := hnot
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen μ₀ hμ₀U
    refine ⟨ε, hε, fun μ hpos hlt hμS ↦ ?_⟩
    have hmemU : μ ∈ U ∩ {μ₀}ᶜ ∩ S :=
      ⟨⟨hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt),
        sub_ne_zero.mp (norm_pos_iff.mp hpos)⟩, hμS⟩
    rwa [hemp] at hmemU
  · obtain ⟨μ, hμS, hpos, hlt⟩ := exists_mem_of_mem_derivedSet hmem hε; exact hall μ hpos hlt hμS

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma smul_one_sub_eq_neg_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ • (1 : X →L[ℂ] X) - T = -(T - μ • (1 : X →L[ℂ] X)) := by abel
private def negEquivL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : E ≃L[ℂ] E :=
  (LinearIsometryEquiv.neg ℂ (E := E)).toContinuousLinearEquiv
private lemma neg_eq_negEquivL_comp (B : X →L[ℂ] Y) :
    (-B) = (negEquivL Y : Y →L[ℂ] Y).comp B := by ext x; rfl

/-- Negating a continuous linear map preserves its nullity. -/
@[simp, grind =] theorem nullity_neg (A : X →L[ℂ] Y) : (-A).nullity = A.nullity := by
  rw [neg_eq_negEquivL_comp, ContinuousLinearMap.nullity_equiv_comp]
/-- Negating a continuous linear map preserves its deficiency. -/
@[simp, grind =] theorem deficiency_neg (A : X →L[ℂ] Y) : (-A).deficiency = A.deficiency := by
  rw [neg_eq_negEquivL_comp, ContinuousLinearMap.deficiency_equiv_comp]
/-- Negating a continuous linear map preserves its extended Fredholm index. -/
@[simp, grind =] theorem extendedIndex_neg (A : X →L[ℂ] Y) :
    (-A).extendedIndex = A.extendedIndex := by
  rw [neg_eq_negEquivL_comp, ContinuousLinearMap.extendedIndex_equiv_comp]
/-- Negation invariance of finite ascent. -/
theorem hasFiniteAscent_neg_iff (A : X →L[ℂ] X) :
    Module.End.HasFiniteAscent ((-A : X →L[ℂ] X) : Module.End ℂ X) ↔
      Module.End.HasFiniteAscent (A : Module.End ℂ X) := by
  rw [← Module.End.ascent_lt_top_iff, ← Module.End.ascent_lt_top_iff,
    ContinuousLinearMap.toLinearMap_neg, Module.End.ascent_neg]
/-- Negation invariance of finite descent. -/
theorem hasFiniteDescent_neg_iff (A : X →L[ℂ] X) :
    Module.End.HasFiniteDescent ((-A : X →L[ℂ] X) : Module.End ℂ X) ↔
      Module.End.HasFiniteDescent (A : Module.End ℂ X) := by
  rw [← Module.End.descent_lt_top_iff, ← Module.End.descent_lt_top_iff,
    ContinuousLinearMap.toLinearMap_neg, Module.End.descent_neg]
/-- Negation invariance of `ContinuousLinearMap.IsUpperSemiFredholm`. -/
theorem isUpperSemiFredholm_neg_iff (A : X →L[ℂ] Y) :
    (-A).IsUpperSemiFredholm ↔ A.IsUpperSemiFredholm :=
  ⟨fun h ↦ neg_neg A ▸ neg_eq_negEquivL_comp (-A) ▸ h.equiv_comp (negEquivL Y),
    fun h ↦ neg_eq_negEquivL_comp A ▸ h.equiv_comp (negEquivL Y)⟩
/-- Negation invariance of `ContinuousLinearMap.HasClosedFiniteCoker`. -/
theorem hasClosedFiniteCoker_neg_iff (A : X →L[ℂ] Y) :
    (-A).HasClosedFiniteCoker ↔ A.HasClosedFiniteCoker := by
  have hstrict : Topology.IsStrictMap (-A) ↔ Topology.IsStrictMap A :=
    (Homeomorph.neg Y).comp_isStrictMap_iff (f := A)
  have hrange : (-A).range = A.range := by
    rw [ContinuousLinearMap.toLinearMap_neg, LinearMap.range_neg]
  rw [ContinuousLinearMap.hasClosedFiniteCoker_iff, ContinuousLinearMap.hasClosedFiniteCoker_iff,
    hstrict, hrange]
/-- Negation invariance of `ContinuousLinearMap.IsUpperSemiWeyl`. -/
theorem isUpperSemiWeyl_neg_iff (A : X →L[ℂ] Y) :
    (-A).IsUpperSemiWeyl ↔ A.IsUpperSemiWeyl := by
  rw [ContinuousLinearMap.isUpperSemiWeyl_iff, ContinuousLinearMap.isUpperSemiWeyl_iff,
    isUpperSemiFredholm_neg_iff, extendedIndex_neg]
/-- Negation invariance of `ContinuousLinearMap.IsFredholm`. -/
theorem isFredholm_neg_iff (A : X →L[ℂ] Y) : (-A).IsFredholm ↔ A.IsFredholm :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, ContinuousLinearMap.IsFredholm.neg⟩

/-- Shift sign symmetry of nullity between $\mu I - T$ and $T - \mu I$. -/
theorem nullity_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).nullity = (T - μ • (1 : X →L[ℂ] X)).nullity := by
  rw [smul_one_sub_eq_neg_sub_smul_one, nullity_neg]
/-- Shift sign symmetry of deficiency between $\mu I - T$ and $T - \mu I$. -/
theorem deficiency_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).deficiency = (T - μ • (1 : X →L[ℂ] X)).deficiency := by
  rw [smul_one_sub_eq_neg_sub_smul_one, deficiency_neg]
/-- Shift sign symmetry of the extended Fredholm index between $\mu I - T$ and $T - \mu I$. -/
theorem extendedIndex_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).extendedIndex = (T - μ • (1 : X →L[ℂ] X)).extendedIndex := by
  rw [smul_one_sub_eq_neg_sub_smul_one, extendedIndex_neg]
/-- Shift sign symmetry of ascent between $\mu I - T$ and $T - \mu I$. -/
theorem ascent_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    Module.End.ascent ((μ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) =
      Module.End.ascent ((T - μ • (1 : X →L[ℂ] X) : X →L[ℂ] X) : Module.End ℂ X) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, ContinuousLinearMap.toLinearMap_neg, Module.End.ascent_neg]
/-- Shift sign symmetry of descent between $\mu I - T$ and $T - \mu I$. -/
theorem descent_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    Module.End.descent ((μ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) =
      Module.End.descent ((T - μ • (1 : X →L[ℂ] X) : X →L[ℂ] X) : Module.End ℂ X) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, ContinuousLinearMap.toLinearMap_neg, Module.End.descent_neg]
/-- Shift sign symmetry of finite ascent between $\mu I - T$ and $T - \mu I$. -/
theorem hasFiniteAscent_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    Module.End.HasFiniteAscent ((μ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ↔
      Module.End.HasFiniteAscent ((T - μ • (1 : X →L[ℂ] X) : X →L[ℂ] X) : Module.End ℂ X) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, hasFiniteAscent_neg_iff]
/-- Shift sign symmetry of finite descent between $\mu I - T$ and $T - \mu I$. -/
theorem hasFiniteDescent_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    Module.End.HasFiniteDescent ((μ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) ↔
      Module.End.HasFiniteDescent ((T - μ • (1 : X →L[ℂ] X) : X →L[ℂ] X) : Module.End ℂ X) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, hasFiniteDescent_neg_iff]
/-- Shift sign symmetry of `IsUpperSemiFredholm` between $\mu I - T$ and $T - \mu I$. -/
theorem isUpperSemiFredholm_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm ↔
      (T - μ • (1 : X →L[ℂ] X)).IsUpperSemiFredholm := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isUpperSemiFredholm_neg_iff]
/-- Shift sign symmetry of `IsUpperSemiWeyl` between $\mu I - T$ and $T - \mu I$. -/
theorem isUpperSemiWeyl_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiWeyl ↔ (T - μ • (1 : X →L[ℂ] X)).IsUpperSemiWeyl := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isUpperSemiWeyl_neg_iff]
/-- Shift sign symmetry of `IsFredholm` between $\mu I - T$ and $T - \mu I$. -/
theorem isFredholm_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).IsFredholm ↔ (T - μ • (1 : X →L[ℂ] X)).IsFredholm := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isFredholm_neg_iff]
/-- Shift sign symmetry of `IsWeyl` between $\mu I - T$ and $T - \mu I$. -/
theorem isWeyl_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).IsWeyl ↔ (T - μ • (1 : X →L[ℂ] X)).IsWeyl := by
  rw [smul_one_sub_eq_neg_sub_smul_one, ContinuousLinearMap.isWeyl_neg_iff]
/-- Shift sign symmetry of `IsBrowder` between $\mu I - T$ and $T - \mu I$. -/
theorem isBrowder_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    (μ • (1 : X →L[ℂ] X) - T).IsBrowder ↔ (T - μ • (1 : X →L[ℂ] X)).IsBrowder := by
  rw [smul_one_sub_eq_neg_sub_smul_one, ContinuousLinearMap.isBrowder_neg_iff]
/-- Membership in `upperSemiFredholmSpectrum ℂ T` written with $\mu I - T$. -/
theorem mem_upperSemiFredholmSpectrum_iff_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ T.upperSemiFredholmSpectrum ℂ ↔ ¬ (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
  rw [ContinuousLinearMap.mem_upperSemiFredholmSpectrum_iff, isUpperSemiFredholm_smul_one_sub_iff]
/-- Membership in `upperSemiWeylSpectrum ℂ T` written with $\mu I - T$. -/
theorem mem_upperSemiWeylSpectrum_iff_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ T.upperSemiWeylSpectrum ℂ ↔ ¬ (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiWeyl := by
  rw [ContinuousLinearMap.mem_upperSemiWeylSpectrum_iff, isUpperSemiWeyl_smul_one_sub_iff]
/-- Membership in `essentialSpectrum ℂ T` written with $\mu I - T$. -/
theorem mem_essentialSpectrum_iff_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ T.essentialSpectrum ℂ ↔ ¬ (μ • (1 : X →L[ℂ] X) - T).IsFredholm := by
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, isFredholm_smul_one_sub_iff]
/-- Membership in `weylSpectrum ℂ T` written with $\mu I - T$. -/
theorem mem_weylSpectrum_iff_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ T.weylSpectrum ℂ ↔ ¬ (μ • (1 : X →L[ℂ] X) - T).IsWeyl := by
  rw [ContinuousLinearMap.mem_weylSpectrum_iff, isWeyl_smul_one_sub_iff]
/-- Membership in `browderSpectrum ℂ T` written with $\mu I - T$. -/
theorem mem_browderSpectrum_iff_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∈ T.browderSpectrum ℂ ↔ ¬ (μ • (1 : X →L[ℂ] X) - T).IsBrowder := by
  rw [ContinuousLinearMap.mem_browderSpectrum_iff, isBrowder_smul_one_sub_iff]
/-- Non-membership in `approximatePointSpectrum` written with $\mu I - T$ bounded below. -/
theorem notMem_approximatePointSpectrum_iff_smul_one_sub (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∉ T.approximatePointSpectrum ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ≤ ‖(μ • (1 : X →L[ℂ] X) - T) x‖ := by
  rw [T.notMem_approximatePointSpectrum_iff μ]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [smul_one_sub_eq_neg_sub_smul_one, neg_apply, norm_neg]; rfl
/-- Non-membership in `approximatePointSpectrum` written with $T - \mu I$ bounded below. -/
theorem notMem_approximatePointSpectrum_iff_sub_smul_one (T : X →L[ℂ] X) (μ : ℂ) :
    μ ∉ T.approximatePointSpectrum ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖ ≤ ‖(T - μ • (1 : X →L[ℂ] X)) x‖ :=
  T.notMem_approximatePointSpectrum_iff μ

end IsolatedAndSignSymmetry

/-! ### 2. Banach Semi-Fredholm, Semi-Weyl, Semi-Browder, Left Drazin, and B-Fredholm Classes -/

section OperatorClasses

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- $T \colon X \to_L Y$ is *Banach lower semi-Fredholm* if $\beta(T) < \infty$. -/
def IsBanachLowerSemiFredholm (T : X →L[ℂ] Y) : Prop := T.deficiency < ⊤
/-- Definitional expansion of `IsBanachLowerSemiFredholm`. -/
theorem isBanachLowerSemiFredholm_def (T : X →L[ℂ] Y) :
    IsBanachLowerSemiFredholm T = (T.deficiency < ⊤) := rfl
/-- Characterization of `IsBanachLowerSemiFredholm` by $\beta(T) < \infty$. -/
@[simp, grind =] theorem isBanachLowerSemiFredholm_iff (T : X →L[ℂ] Y) :
    IsBanachLowerSemiFredholm T ↔ T.deficiency < ⊤ := Iff.rfl
/-- `IsBanachLowerSemiFredholm T` holds iff `T.range` has finite codimension in `Y`. -/
theorem isBanachLowerSemiFredholm_iff_cofg_range (T : X →L[ℂ] Y) :
    IsBanachLowerSemiFredholm T ↔ T.range.CoFG := T.deficiency_lt_top_iff
/-- Negation invariance of `IsBanachLowerSemiFredholm`. -/
theorem isBanachLowerSemiFredholm_neg_iff (T : X →L[ℂ] Y) :
    IsBanachLowerSemiFredholm (-T) ↔ IsBanachLowerSemiFredholm T := by
  rw [isBanachLowerSemiFredholm_iff, isBanachLowerSemiFredholm_iff, deficiency_neg]
/-- Shift sign symmetry of `IsBanachLowerSemiFredholm` between $\mu I - T$ and $T - \mu I$. -/
theorem isBanachLowerSemiFredholm_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    IsBanachLowerSemiFredholm (μ • (1 : X →L[ℂ] X) - T) ↔
      IsBanachLowerSemiFredholm (T - μ • (1 : X →L[ℂ] X)) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isBanachLowerSemiFredholm_neg_iff]
/-- Between complex Banach spaces, $\beta(T) < \infty$ is equivalent to `T.HasClosedFiniteCoker`. -/
theorem isBanachLowerSemiFredholm_iff_hasClosedFiniteCoker [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) : IsBanachLowerSemiFredholm T ↔ T.HasClosedFiniteCoker :=
  (isBanachLowerSemiFredholm_iff_cofg_range T).trans T.hasClosedFiniteCoker_iff_cofg_range.symm
/-- Between complex Banach spaces, every `IsBanachLowerSemiFredholm` operator has closed range. -/
theorem IsBanachLowerSemiFredholm.isClosed_range [CompleteSpace X] [CompleteSpace Y]
    {T : X →L[ℂ] Y} (hT : IsBanachLowerSemiFredholm T) : IsClosed (T.range : Set Y) :=
  ((isBanachLowerSemiFredholm_iff_hasClosedFiniteCoker T).mp hT).isClosed_range
/-- Between complex Banach spaces, $T$ is Fredholm iff upper and Banach lower semi-Fredholm. -/
theorem isFredholm_iff_isUpperSemiFredholm_and_isBanachLowerSemiFredholm
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    T.IsFredholm ↔ T.IsUpperSemiFredholm ∧ IsBanachLowerSemiFredholm T := by
  rw [T.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker,
    isBanachLowerSemiFredholm_iff_hasClosedFiniteCoker]
/-- Every Fredholm operator has finite deficiency and is Banach lower semi-Fredholm. -/
theorem IsFredholm.isBanachLowerSemiFredholm {T : X →L[ℂ] Y} (hT : T.IsFredholm) :
    IsBanachLowerSemiFredholm T :=
  (isBanachLowerSemiFredholm_iff_cofg_range T).mpr hT.finite_coker
/-- On complex Hilbert spaces, `IsBanachLowerSemiFredholm` coincides with `IsLowerSemiFredholm`. -/
theorem isBanachLowerSemiFredholm_iff_isLowerSemiFredholm
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (T : H₁ →L[ℂ] H₂) :
    IsBanachLowerSemiFredholm T ↔ T.IsLowerSemiFredholm :=
  (isBanachLowerSemiFredholm_iff_cofg_range T).trans T.isLowerSemiFredholm_iff_cofg_range.symm

/-- $T \colon X \to_L Y$ is *Banach lower semi-Weyl* if $\beta(T) < \infty$ and
$\mathrm{ind}(T) \ge 0$. -/
def IsBanachLowerSemiWeyl (T : X →L[ℂ] Y) : Prop :=
  IsBanachLowerSemiFredholm T ∧ 0 ≤ T.extendedIndex
/-- Definitional expansion of `IsBanachLowerSemiWeyl`. -/
theorem isBanachLowerSemiWeyl_def (T : X →L[ℂ] Y) :
    IsBanachLowerSemiWeyl T = (IsBanachLowerSemiFredholm T ∧ 0 ≤ T.extendedIndex) := rfl
/-- Characterization of `IsBanachLowerSemiWeyl`. -/
@[simp, grind =] theorem isBanachLowerSemiWeyl_iff (T : X →L[ℂ] Y) :
    IsBanachLowerSemiWeyl T ↔ IsBanachLowerSemiFredholm T ∧ 0 ≤ T.extendedIndex := Iff.rfl
/-- Every Banach lower semi-Weyl operator is Banach lower semi-Fredholm. -/
theorem IsBanachLowerSemiWeyl.isBanachLowerSemiFredholm {T : X →L[ℂ] Y}
    (hT : IsBanachLowerSemiWeyl T) : IsBanachLowerSemiFredholm T := hT.1
/-- Every Banach lower semi-Weyl operator has nonnegative extended Fredholm index. -/
theorem IsBanachLowerSemiWeyl.zero_le_extendedIndex {T : X →L[ℂ] Y}
    (hT : IsBanachLowerSemiWeyl T) : 0 ≤ T.extendedIndex := hT.2
/-- Defect characterization of `IsBanachLowerSemiWeyl`: $\beta(T) < \infty$ and
$\beta(T) \le \alpha(T)$ in $\mathbb{N}_\infty$. -/
theorem isBanachLowerSemiWeyl_iff_deficiency_lt_top_and_le_nullity (T : X →L[ℂ] Y) :
    IsBanachLowerSemiWeyl T ↔ T.deficiency < ⊤ ∧ T.deficiency ≤ T.nullity := by
  rw [isBanachLowerSemiWeyl_iff, isBanachLowerSemiFredholm_iff]
  refine and_congr_right fun hdef ↦ ?_
  have hc : T.range.CoFG := T.deficiency_lt_top_iff.mp hdef
  by_cases hk : FiniteDimensional ℂ T.ker
  · have hfl : (T : X →ₗ[ℂ] Y).IsFredholmLinearMap := ⟨hk, hc⟩
    rw [T.extendedIndex_of_finite_ker_coker hk hc, EReal.coe_nonneg, Int.cast_nonneg_iff,
      T.index_def, hfl.zero_le_index_iff, ← T.deficiency_def, ← T.nullity_def]
  · rw [(T.extendedIndex_eq_top_iff).mpr ⟨hk, hc⟩, (T.nullity_eq_top_iff).mpr hk]; simp
/-- Negation invariance of `IsBanachLowerSemiWeyl`. -/
theorem isBanachLowerSemiWeyl_neg_iff (T : X →L[ℂ] Y) :
    IsBanachLowerSemiWeyl (-T) ↔ IsBanachLowerSemiWeyl T := by
  rw [isBanachLowerSemiWeyl_iff, isBanachLowerSemiWeyl_iff, isBanachLowerSemiFredholm_neg_iff,
    extendedIndex_neg]
/-- Shift sign symmetry of `IsBanachLowerSemiWeyl` between $\mu I - T$ and $T - \mu I$. -/
theorem isBanachLowerSemiWeyl_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    IsBanachLowerSemiWeyl (μ • (1 : X →L[ℂ] X) - T) ↔
      IsBanachLowerSemiWeyl (T - μ • (1 : X →L[ℂ] X)) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isBanachLowerSemiWeyl_neg_iff]
/-- Every Weyl operator is Banach lower semi-Weyl. -/
theorem IsWeyl.isBanachLowerSemiWeyl {T : X →L[ℂ] Y} (hT : T.IsWeyl) : IsBanachLowerSemiWeyl T :=
  ⟨IsFredholm.isBanachLowerSemiFredholm hT.isFredholm,
    by simp [T.extendedIndex_of_isFredholm hT.isFredholm, hT.index_eq_zero]⟩
/-- Between complex Banach spaces, $T$ is Weyl iff it is both upper and Banach lower semi-Weyl. -/
theorem isWeyl_iff_isUpperSemiWeyl_and_isBanachLowerSemiWeyl [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) : T.IsWeyl ↔ T.IsUpperSemiWeyl ∧ IsBanachLowerSemiWeyl T := by
  refine ⟨fun h ↦ ⟨h.isUpperSemiWeyl, IsWeyl.isBanachLowerSemiWeyl h⟩, fun ⟨hu, hl⟩ ↦ ?_⟩
  have hfred : T.IsFredholm :=
    (isFredholm_iff_isUpperSemiFredholm_and_isBanachLowerSemiFredholm T).mpr ⟨hu.1, hl.1⟩
  have hidx0 : T.extendedIndex = 0 := le_antisymm hu.2 hl.2
  rw [T.extendedIndex_of_isFredholm hfred] at hidx0
  have hreal : (T.index : ℝ) = 0 := by exact_mod_cast hidx0
  exact ContinuousLinearMap.isWeyl_iff.mpr ⟨hfred, by exact_mod_cast hreal⟩
/-- On complex Hilbert spaces, `IsBanachLowerSemiWeyl` coincides with `IsLowerSemiWeyl`. -/
theorem isBanachLowerSemiWeyl_iff_isLowerSemiWeyl
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (T : H₁ →L[ℂ] H₂) :
    IsBanachLowerSemiWeyl T ↔ T.IsLowerSemiWeyl := by
  rw [isBanachLowerSemiWeyl_iff, ContinuousLinearMap.isLowerSemiWeyl_iff,
    isBanachLowerSemiFredholm_iff_isLowerSemiFredholm]

/-- $T \in \mathcal{L}(X)$ is *upper semi-Browder* if upper semi-Fredholm with finite ascent. -/
def IsUpperSemiBrowder (T : X →L[ℂ] X) : Prop :=
  T.IsUpperSemiFredholm ∧ Module.End.HasFiniteAscent (T : Module.End ℂ X)
/-- Definitional expansion of `IsUpperSemiBrowder`. -/
theorem isUpperSemiBrowder_def (T : X →L[ℂ] X) :
    IsUpperSemiBrowder T =
      (T.IsUpperSemiFredholm ∧ Module.End.HasFiniteAscent (T : Module.End ℂ X)) := rfl
/-- Characterization of `IsUpperSemiBrowder`. -/
@[simp, grind =] theorem isUpperSemiBrowder_iff (T : X →L[ℂ] X) :
    IsUpperSemiBrowder T ↔
      T.IsUpperSemiFredholm ∧ Module.End.HasFiniteAscent (T : Module.End ℂ X) := Iff.rfl
/-- Every upper semi-Browder operator is upper semi-Fredholm. -/
theorem IsUpperSemiBrowder.isUpperSemiFredholm {T : X →L[ℂ] X} (hT : IsUpperSemiBrowder T) :
    T.IsUpperSemiFredholm := hT.1
/-- Every upper semi-Browder operator has finite ascent. -/
theorem IsUpperSemiBrowder.hasFiniteAscent {T : X →L[ℂ] X} (hT : IsUpperSemiBrowder T) :
    Module.End.HasFiniteAscent (T : Module.End ℂ X) := hT.2
/-- Every upper semi-Browder operator is upper semi-Weyl ($\mathrm{ind}(T) \le 0$). -/
theorem IsUpperSemiBrowder.isUpperSemiWeyl {T : X →L[ℂ] X} (hT : IsUpperSemiBrowder T) :
    T.IsUpperSemiWeyl :=
  (T.isUpperSemiWeyl_iff_nullity_le_deficiency).mpr
    ⟨hT.1, LinearMap.nullity_le_deficiency_of_hasFiniteAscent hT.2⟩
/-- Negation invariance of `IsUpperSemiBrowder`. -/
theorem isUpperSemiBrowder_neg_iff (T : X →L[ℂ] X) :
    IsUpperSemiBrowder (-T) ↔ IsUpperSemiBrowder T := by
  rw [isUpperSemiBrowder_iff, isUpperSemiBrowder_iff, isUpperSemiFredholm_neg_iff,
    hasFiniteAscent_neg_iff]
/-- Shift sign symmetry of `IsUpperSemiBrowder` between $\mu I - T$ and $T - \mu I$. -/
theorem isUpperSemiBrowder_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    IsUpperSemiBrowder (μ • (1 : X →L[ℂ] X) - T) ↔
      IsUpperSemiBrowder (T - μ • (1 : X →L[ℂ] X)) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isUpperSemiBrowder_neg_iff]

/-- $T \in \mathcal{L}(X)$ is *lower semi-Browder* if $\beta(T) < \infty$ with finite descent. -/
def IsLowerSemiBrowder (T : X →L[ℂ] X) : Prop :=
  IsBanachLowerSemiFredholm T ∧ Module.End.HasFiniteDescent (T : Module.End ℂ X)
/-- Definitional expansion of `IsLowerSemiBrowder`. -/
theorem isLowerSemiBrowder_def (T : X →L[ℂ] X) :
    IsLowerSemiBrowder T =
      (IsBanachLowerSemiFredholm T ∧ Module.End.HasFiniteDescent (T : Module.End ℂ X)) := rfl
/-- Characterization of `IsLowerSemiBrowder`. -/
@[simp, grind =] theorem isLowerSemiBrowder_iff (T : X →L[ℂ] X) :
    IsLowerSemiBrowder T ↔
      IsBanachLowerSemiFredholm T ∧ Module.End.HasFiniteDescent (T : Module.End ℂ X) := Iff.rfl
/-- Every lower semi-Browder operator is Banach lower semi-Fredholm. -/
theorem IsLowerSemiBrowder.isBanachLowerSemiFredholm {T : X →L[ℂ] X} (hT : IsLowerSemiBrowder T) :
    IsBanachLowerSemiFredholm T := hT.1
/-- Every lower semi-Browder operator has finite descent. -/
theorem IsLowerSemiBrowder.hasFiniteDescent {T : X →L[ℂ] X} (hT : IsLowerSemiBrowder T) :
    Module.End.HasFiniteDescent (T : Module.End ℂ X) := hT.2
/-- Every lower semi-Browder operator is Banach lower semi-Weyl ($\mathrm{ind}(T) \ge 0$). -/
theorem IsLowerSemiBrowder.isBanachLowerSemiWeyl {T : X →L[ℂ] X} (hT : IsLowerSemiBrowder T) :
    IsBanachLowerSemiWeyl T :=
  (isBanachLowerSemiWeyl_iff_deficiency_lt_top_and_le_nullity T).mpr
    ⟨hT.1, LinearMap.deficiency_le_nullity_of_hasFiniteDescent hT.2⟩
/-- Negation invariance of `IsLowerSemiBrowder`. -/
theorem isLowerSemiBrowder_neg_iff (T : X →L[ℂ] X) :
    IsLowerSemiBrowder (-T) ↔ IsLowerSemiBrowder T := by
  rw [isLowerSemiBrowder_iff, isLowerSemiBrowder_iff, isBanachLowerSemiFredholm_neg_iff,
    hasFiniteDescent_neg_iff]
/-- Shift sign symmetry of `IsLowerSemiBrowder` between $\mu I - T$ and $T - \mu I$. -/
theorem isLowerSemiBrowder_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    IsLowerSemiBrowder (μ • (1 : X →L[ℂ] X) - T) ↔
      IsLowerSemiBrowder (T - μ • (1 : X →L[ℂ] X)) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isLowerSemiBrowder_neg_iff]
/-- On a complex Banach space, $T$ is Browder iff it is both upper and lower semi-Browder. -/
theorem isBrowder_iff_isUpperSemiBrowder_and_isLowerSemiBrowder [CompleteSpace X] (T : X →L[ℂ] X) :
    T.IsBrowder ↔ IsUpperSemiBrowder T ∧ IsLowerSemiBrowder T := by
  rw [ContinuousLinearMap.isBrowder_iff, isUpperSemiBrowder_iff, isLowerSemiBrowder_iff,
    isFredholm_iff_isUpperSemiFredholm_and_isBanachLowerSemiFredholm]; tauto

/-- $T \in \mathcal{L}(X)$ is *left Drazin invertible* if its ascent $p = p(T)$ is finite and
$\mathrm{ran}(T^{p+1})$ is closed in $X$. -/
def IsLeftDrazinInvertible (T : X →L[ℂ] X) : Prop :=
  ∃ p : ℕ, Module.End.ascent (T : Module.End ℂ X) = p ∧
    IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ (p + 1)) : Set X)
/-- Definitional expansion of `IsLeftDrazinInvertible`. -/
theorem isLeftDrazinInvertible_def (T : X →L[ℂ] X) :
    IsLeftDrazinInvertible T = (∃ p : ℕ, Module.End.ascent (T : Module.End ℂ X) = p ∧
      IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ (p + 1)) : Set X)) := rfl
/-- Characterization of `IsLeftDrazinInvertible`. -/
@[simp, grind =] theorem isLeftDrazinInvertible_iff (T : X →L[ℂ] X) :
    IsLeftDrazinInvertible T ↔ ∃ p : ℕ, Module.End.ascent (T : Module.End ℂ X) = p ∧
      IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ (p + 1)) : Set X) := Iff.rfl
/-- Every left Drazin invertible operator has finite ascent. -/
theorem IsLeftDrazinInvertible.hasFiniteAscent {T : X →L[ℂ] X} (hT : IsLeftDrazinInvertible T) :
    Module.End.HasFiniteAscent (T : Module.End ℂ X) := by
  obtain ⟨p, hp, -⟩ := hT; exact (Module.End.ascent_lt_top_iff _).mp (hp ▸ ENat.natCast_lt_top p)

private lemma range_neg_pow_eq (T : X →L[ℂ] X) (n : ℕ) :
    LinearMap.range (((-T : X →L[ℂ] X) : Module.End ℂ X) ^ n) =
      LinearMap.range ((T : Module.End ℂ X) ^ n) := by
  rw [ContinuousLinearMap.toLinearMap_neg, neg_pow]
  rcases neg_one_pow_eq_or (Module.End ℂ X) n with h | h <;> simp [h]

/-- Negation invariance of `IsLeftDrazinInvertible`. -/
theorem isLeftDrazinInvertible_neg_iff (T : X →L[ℂ] X) :
    IsLeftDrazinInvertible (-T) ↔ IsLeftDrazinInvertible T := by
  simp only [isLeftDrazinInvertible_iff, range_neg_pow_eq]
  refine exists_congr fun p ↦ and_congr_left' ?_
  rw [ContinuousLinearMap.toLinearMap_neg, Module.End.ascent_neg]
/-- Shift sign symmetry of `IsLeftDrazinInvertible` between $\mu I - T$ and $T - \mu I$. -/
theorem isLeftDrazinInvertible_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    IsLeftDrazinInvertible (μ • (1 : X →L[ℂ] X) - T) ↔
      IsLeftDrazinInvertible (T - μ • (1 : X →L[ℂ] X)) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isLeftDrazinInvertible_neg_iff]

/-- Invariance of the iterated range $\mathrm{ran}(T^n)$ under $T$. -/
theorem mem_range_pow_of_mem (T : X →L[ℂ] X) (n : ℕ)
    {y : X} (hy : y ∈ LinearMap.range ((T : Module.End ℂ X) ^ n)) :
    T y ∈ LinearMap.range ((T : Module.End ℂ X) ^ n) := by
  rcases hy with ⟨x, rfl⟩
  exact ⟨T x, by
    change ((T : Module.End ℂ X) ^ n * (T : Module.End ℂ X)) x =
      ((T : Module.End ℂ X) * (T : Module.End ℂ X) ^ n) x
    rw [← pow_succ, ← pow_succ']⟩

/-- The bounded linear restriction $T_{[n]} = T|_{T^n(X)}$ of $T \in \mathcal{L}(X)$ to
$\mathrm{ran}(T^n)$. -/
def rangePowRestrict (T : X →L[ℂ] X) (n : ℕ) :
    LinearMap.range ((T : Module.End ℂ X) ^ n) →L[ℂ] LinearMap.range ((T : Module.End ℂ X) ^ n) :=
  (T.comp (LinearMap.range ((T : Module.End ℂ X) ^ n)).subtypeL).codRestrict
    (LinearMap.range ((T : Module.End ℂ X) ^ n)) (fun y ↦ mem_range_pow_of_mem T n y.2)
/-- Definitional expansion of `rangePowRestrict`. -/
theorem rangePowRestrict_def (T : X →L[ℂ] X) (n : ℕ) :
    rangePowRestrict T n =
      (T.comp (LinearMap.range ((T : Module.End ℂ X) ^ n)).subtypeL).codRestrict
        (LinearMap.range ((T : Module.End ℂ X) ^ n)) (fun y ↦ mem_range_pow_of_mem T n y.2) := rfl
/-- Evaluating `rangePowRestrict T n` as an element of $X$ applies $T$. -/
theorem coe_rangePowRestrict_apply (T : X →L[ℂ] X) (n : ℕ)
    (y : LinearMap.range ((T : Module.End ℂ X) ^ n)) : (rangePowRestrict T n y : X) = T (y : X) :=
  rfl
/-- Explicit subtype formula for `rangePowRestrict T n y`. -/
@[simp, grind =] theorem rangePowRestrict_apply (T : X →L[ℂ] X) (n : ℕ)
    (y : LinearMap.range ((T : Module.End ℂ X) ^ n)) :
    rangePowRestrict T n y = ⟨T (y : X), mem_range_pow_of_mem T n y.2⟩ := rfl

/-- $T \in \mathcal{L}(X)$ is *B-Fredholm* if $\mathrm{ran}(T^n)$ is closed and $T_{[n]}$ is
Fredholm for some $n \in \mathbb{N}$. -/
def IsBFredholm (T : X →L[ℂ] X) : Prop :=
  ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
    (rangePowRestrict T n).IsFredholm
/-- Definitional expansion of `IsBFredholm`. -/
theorem isBFredholm_def (T : X →L[ℂ] X) :
    IsBFredholm T = (∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      (rangePowRestrict T n).IsFredholm) := rfl
/-- Characterization of `IsBFredholm`. -/
@[simp, grind =] theorem isBFredholm_iff (T : X →L[ℂ] X) :
    IsBFredholm T ↔ ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      (rangePowRestrict T n).IsFredholm := Iff.rfl

/-- $T \in \mathcal{L}(X)$ is *upper semi B-Fredholm* if $\mathrm{ran}(T^n)$ is closed and
$T_{[n]}$ is upper semi-Fredholm for some $n \in \mathbb{N}$. -/
def IsUpperSemiBFredholm (T : X →L[ℂ] X) : Prop :=
  ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
    (rangePowRestrict T n).IsUpperSemiFredholm
/-- Definitional expansion of `IsUpperSemiBFredholm`. -/
theorem isUpperSemiBFredholm_def (T : X →L[ℂ] X) :
    IsUpperSemiBFredholm T =
      (∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
        (rangePowRestrict T n).IsUpperSemiFredholm) := rfl
/-- Characterization of `IsUpperSemiBFredholm`. -/
@[simp, grind =] theorem isUpperSemiBFredholm_iff (T : X →L[ℂ] X) :
    IsUpperSemiBFredholm T ↔
      ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
        (rangePowRestrict T n).IsUpperSemiFredholm := Iff.rfl

/-- $T \in \mathcal{L}(X)$ is *lower semi B-Fredholm* if $\mathrm{ran}(T^n)$ is closed and
$T_{[n]}$ is Banach lower semi-Fredholm for some $n \in \mathbb{N}$. -/
def IsLowerSemiBFredholm (T : X →L[ℂ] X) : Prop :=
  ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
    IsBanachLowerSemiFredholm (rangePowRestrict T n)
/-- Definitional expansion of `IsLowerSemiBFredholm`. -/
theorem isLowerSemiBFredholm_def (T : X →L[ℂ] X) :
    IsLowerSemiBFredholm T =
      (∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
        IsBanachLowerSemiFredholm (rangePowRestrict T n)) := rfl
/-- Characterization of `IsLowerSemiBFredholm`. -/
@[simp, grind =] theorem isLowerSemiBFredholm_iff (T : X →L[ℂ] X) :
    IsLowerSemiBFredholm T ↔
      ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
        IsBanachLowerSemiFredholm (rangePowRestrict T n) := Iff.rfl

/-- $T \in \mathcal{L}(X)$ is *B-Weyl* if $\mathrm{ran}(T^n)$ is closed and $T_{[n]}$ is Weyl for
some $n \in \mathbb{N}$. -/
def IsBWeyl (T : X →L[ℂ] X) : Prop :=
  ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
    (rangePowRestrict T n).IsWeyl
/-- Definitional expansion of `IsBWeyl`. -/
theorem isBWeyl_def (T : X →L[ℂ] X) :
    IsBWeyl T = (∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      (rangePowRestrict T n).IsWeyl) := rfl
/-- Characterization of `IsBWeyl`. -/
@[simp, grind =] theorem isBWeyl_iff (T : X →L[ℂ] X) :
    IsBWeyl T ↔ ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      (rangePowRestrict T n).IsWeyl := Iff.rfl

/-- $T \in \mathcal{L}(X)$ is *upper semi B-Weyl* if $\mathrm{ran}(T^n)$ is closed and $T_{[n]}$ is
upper semi-Weyl for some $n \in \mathbb{N}$. -/
def IsUpperSemiBWeyl (T : X →L[ℂ] X) : Prop :=
  ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
    (rangePowRestrict T n).IsUpperSemiWeyl
/-- Definitional expansion of `IsUpperSemiBWeyl`. -/
theorem isUpperSemiBWeyl_def (T : X →L[ℂ] X) :
    IsUpperSemiBWeyl T = (∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      (rangePowRestrict T n).IsUpperSemiWeyl) := rfl
/-- Characterization of `IsUpperSemiBWeyl`. -/
@[simp, grind =] theorem isUpperSemiBWeyl_iff (T : X →L[ℂ] X) :
    IsUpperSemiBWeyl T ↔ ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      (rangePowRestrict T n).IsUpperSemiWeyl := Iff.rfl

/-- $T \in \mathcal{L}(X)$ is *lower semi B-Weyl* if $\mathrm{ran}(T^n)$ is closed and $T_{[n]}$ is
Banach lower semi-Weyl for some $n \in \mathbb{N}$. -/
def IsLowerSemiBWeyl (T : X →L[ℂ] X) : Prop :=
  ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
    IsBanachLowerSemiWeyl (rangePowRestrict T n)
/-- Definitional expansion of `IsLowerSemiBWeyl`. -/
theorem isLowerSemiBWeyl_def (T : X →L[ℂ] X) :
    IsLowerSemiBWeyl T = (∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      IsBanachLowerSemiWeyl (rangePowRestrict T n)) := rfl
/-- Characterization of `IsLowerSemiBWeyl`. -/
@[simp, grind =] theorem isLowerSemiBWeyl_iff (T : X →L[ℂ] X) :
    IsLowerSemiBWeyl T ↔ ∃ n : ℕ, IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ n) : Set X) ∧
      IsBanachLowerSemiWeyl (rangePowRestrict T n) := Iff.rfl

/-- Every B-Fredholm operator is upper semi B-Fredholm. -/
theorem IsBFredholm.isUpperSemiBFredholm {T : X →L[ℂ] X} (hT : IsBFredholm T) :
    IsUpperSemiBFredholm T := by obtain ⟨n, hc, h⟩ := hT; exact ⟨n, hc, h.isUpperSemiFredholm⟩
/-- Every B-Fredholm operator is lower semi B-Fredholm. -/
theorem IsBFredholm.isLowerSemiBFredholm {T : X →L[ℂ] X} (hT : IsBFredholm T) :
    IsLowerSemiBFredholm T := by
  obtain ⟨n, hc, h⟩ := hT; exact ⟨n, hc, IsFredholm.isBanachLowerSemiFredholm h⟩
/-- Every B-Weyl operator is B-Fredholm. -/
theorem IsBWeyl.isBFredholm {T : X →L[ℂ] X} (hT : IsBWeyl T) : IsBFredholm T := by
  obtain ⟨n, hc, h⟩ := hT; exact ⟨n, hc, h.isFredholm⟩
/-- Every B-Weyl operator is upper semi B-Weyl. -/
theorem IsBWeyl.isUpperSemiBWeyl {T : X →L[ℂ] X} (hT : IsBWeyl T) : IsUpperSemiBWeyl T := by
  obtain ⟨n, hc, h⟩ := hT; exact ⟨n, hc, h.isUpperSemiWeyl⟩
/-- Every B-Weyl operator is lower semi B-Weyl. -/
theorem IsBWeyl.isLowerSemiBWeyl {T : X →L[ℂ] X} (hT : IsBWeyl T) : IsLowerSemiBWeyl T := by
  obtain ⟨n, hc, h⟩ := hT; exact ⟨n, hc, IsWeyl.isBanachLowerSemiWeyl h⟩
/-- Every upper semi B-Weyl operator is upper semi B-Fredholm. -/
theorem IsUpperSemiBWeyl.isUpperSemiBFredholm {T : X →L[ℂ] X} (hT : IsUpperSemiBWeyl T) :
    IsUpperSemiBFredholm T := by obtain ⟨n, hc, h⟩ := hT; exact ⟨n, hc, h.isUpperSemiFredholm⟩
/-- Every lower semi B-Weyl operator is lower semi B-Fredholm. -/
theorem IsLowerSemiBWeyl.isLowerSemiBFredholm {T : X →L[ℂ] X} (hT : IsLowerSemiBWeyl T) :
    IsLowerSemiBFredholm T := by
  obtain ⟨n, hc, h⟩ := hT; exact ⟨n, hc, h.isBanachLowerSemiFredholm⟩

private def rangePowZeroEquivL (T : X →L[ℂ] X) :
    LinearMap.range ((T : Module.End ℂ X) ^ 0) ≃L[ℂ] X where
  toLinearEquiv := LinearEquiv.ofTop (LinearMap.range ((T : Module.End ℂ X) ^ 0))
    (by rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id])
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _
private lemma isClosed_range_pow_zero (T : X →L[ℂ] X) :
    IsClosed (LinearMap.range ((T : Module.End ℂ X) ^ 0) : Set X) := by
  rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]; exact isClosed_univ
private lemma rangePowRestrict_zero_eq_conj (T : X →L[ℂ] X) :
    rangePowRestrict T 0 =
      ((rangePowZeroEquivL T).symm : X →L[ℂ] LinearMap.range ((T : Module.End ℂ X) ^ 0)).comp
        (T.comp (rangePowZeroEquivL T : LinearMap.range ((T : Module.End ℂ X) ^ 0) →L[ℂ] X)) := by
  ext y; rfl
private lemma isUpperSemiFredholm_rangePowRestrict_zero_iff (T : X →L[ℂ] X) :
    (rangePowRestrict T 0).IsUpperSemiFredholm ↔ T.IsUpperSemiFredholm := by
  refine ⟨fun h ↦ ?_, fun h ↦ rangePowRestrict_zero_eq_conj T ▸
    (h.comp_equiv (rangePowZeroEquivL T)).equiv_comp (rangePowZeroEquivL T).symm⟩
  have h' := (h.equiv_comp (rangePowZeroEquivL T)).comp_equiv (rangePowZeroEquivL T).symm
  rwa [show (((rangePowZeroEquivL T : _ →L[ℂ] X).comp (rangePowRestrict T 0)).comp
      ((rangePowZeroEquivL T).symm : X →L[ℂ] _)) = T by ext x; rfl] at h'
private lemma extendedIndex_rangePowRestrict_zero (T : X →L[ℂ] X) :
    (rangePowRestrict T 0).extendedIndex = T.extendedIndex := by
  rw [rangePowRestrict_zero_eq_conj, ContinuousLinearMap.extendedIndex_equiv_comp,
    ContinuousLinearMap.extendedIndex_comp_equiv]
private lemma deficiency_rangePowRestrict_zero (T : X →L[ℂ] X) :
    (rangePowRestrict T 0).deficiency = T.deficiency := by
  rw [rangePowRestrict_zero_eq_conj, ContinuousLinearMap.deficiency_equiv_comp,
    ContinuousLinearMap.deficiency_comp_equiv]

/-- Every upper semi-Fredholm operator is upper semi B-Fredholm ($n = 0$). -/
theorem IsUpperSemiFredholm.isUpperSemiBFredholm {T : X →L[ℂ] X} (hT : T.IsUpperSemiFredholm) :
    IsUpperSemiBFredholm T :=
  ⟨0, isClosed_range_pow_zero T, (isUpperSemiFredholm_rangePowRestrict_zero_iff T).mpr hT⟩
/-- Every Banach lower semi-Fredholm operator is lower semi B-Fredholm ($n = 0$). -/
theorem IsBanachLowerSemiFredholm.isLowerSemiBFredholm {T : X →L[ℂ] X}
    (hT : IsBanachLowerSemiFredholm T) : IsLowerSemiBFredholm T :=
  ⟨0, isClosed_range_pow_zero T, by rwa [isBanachLowerSemiFredholm_iff,
    deficiency_rangePowRestrict_zero]⟩
/-- Every Fredholm operator is B-Fredholm ($n = 0$). -/
theorem IsFredholm.isBFredholm {T : X →L[ℂ] X} (hT : T.IsFredholm) : IsBFredholm T :=
  ⟨0, isClosed_range_pow_zero T, rangePowRestrict_zero_eq_conj T ▸
    (hT.comp_equiv (rangePowZeroEquivL T)).equiv_comp (rangePowZeroEquivL T).symm⟩
/-- Every upper semi-Weyl operator is upper semi B-Weyl ($n = 0$). -/
theorem IsUpperSemiWeyl.isUpperSemiBWeyl {T : X →L[ℂ] X} (hT : T.IsUpperSemiWeyl) :
    IsUpperSemiBWeyl T :=
  ⟨0, isClosed_range_pow_zero T, ⟨(isUpperSemiFredholm_rangePowRestrict_zero_iff T).mpr hT.1,
    (extendedIndex_rangePowRestrict_zero T).trans_le hT.2⟩⟩
/-- Every Banach lower semi-Weyl operator is lower semi B-Weyl ($n = 0$). -/
theorem IsBanachLowerSemiWeyl.isLowerSemiBWeyl {T : X →L[ℂ] X} (hT : IsBanachLowerSemiWeyl T) :
    IsLowerSemiBWeyl T :=
  ⟨0, isClosed_range_pow_zero T,
    ⟨by rw [isBanachLowerSemiFredholm_iff, deficiency_rangePowRestrict_zero]; exact hT.1,
      hT.2.trans_eq (extendedIndex_rangePowRestrict_zero T).symm⟩⟩
/-- Every Weyl operator is B-Weyl ($n = 0$). -/
theorem IsWeyl.isBWeyl {T : X →L[ℂ] X} (hT : T.IsWeyl) : IsBWeyl T :=
  ⟨0, isClosed_range_pow_zero T, rangePowRestrict_zero_eq_conj T ▸
    (hT.comp_equiv (rangePowZeroEquivL T)).equiv_comp (rangePowZeroEquivL T).symm⟩

private def submoduleOfEqEquivL {S₁ S₂ : Submodule ℂ X} (h : S₁ = S₂) : S₁ ≃L[ℂ] S₂ where
  toLinearEquiv := LinearEquiv.ofEq S₁ S₂ h
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _
private lemma rangePowRestrict_neg_eq_conj (T : X →L[ℂ] X) (n : ℕ) :
    rangePowRestrict (-T) n =
      ((submoduleOfEqEquivL (range_neg_pow_eq T n)).symm : _ →L[ℂ] _).comp
        ((-(rangePowRestrict T n)).comp
          (submoduleOfEqEquivL (range_neg_pow_eq T n) : _ →L[ℂ] _)) := by ext y; rfl

/-- Negation invariance of `IsBFredholm`. -/
theorem isBFredholm_neg_iff (T : X →L[ℂ] X) :
    IsBFredholm (-T) ↔ IsBFredholm T := by
  have hstep (A : X →L[ℂ] X) : IsBFredholm A → IsBFredholm (-A) := fun ⟨n, hc, h⟩ ↦
    ⟨n, by rwa [range_neg_pow_eq], rangePowRestrict_neg_eq_conj A n ▸
      (h.neg.comp_equiv _).equiv_comp _⟩
  exact ⟨fun h ↦ neg_neg T ▸ hstep (-T) h, hstep T⟩
/-- Negation invariance of `IsUpperSemiBFredholm`. -/
theorem isUpperSemiBFredholm_neg_iff (T : X →L[ℂ] X) :
    IsUpperSemiBFredholm (-T) ↔ IsUpperSemiBFredholm T := by
  have hstep (A : X →L[ℂ] X) : IsUpperSemiBFredholm A → IsUpperSemiBFredholm (-A) :=
    fun ⟨n, hc, h⟩ ↦ ⟨n, by rwa [range_neg_pow_eq], rangePowRestrict_neg_eq_conj A n ▸
      (((isUpperSemiFredholm_neg_iff _).mpr h).comp_equiv _).equiv_comp _⟩
  exact ⟨fun h ↦ neg_neg T ▸ hstep (-T) h, hstep T⟩
/-- Negation invariance of `IsLowerSemiBFredholm`. -/
theorem isLowerSemiBFredholm_neg_iff (T : X →L[ℂ] X) :
    IsLowerSemiBFredholm (-T) ↔ IsLowerSemiBFredholm T := by
  have hstep (A : X →L[ℂ] X) : IsLowerSemiBFredholm A → IsLowerSemiBFredholm (-A) :=
    fun ⟨n, hc, h⟩ ↦ ⟨n, by rwa [range_neg_pow_eq], by
      rw [isBanachLowerSemiFredholm_iff, rangePowRestrict_neg_eq_conj,
        ContinuousLinearMap.deficiency_equiv_comp, ContinuousLinearMap.deficiency_comp_equiv,
        deficiency_neg]; exact h⟩
  exact ⟨fun h ↦ neg_neg T ▸ hstep (-T) h, hstep T⟩
/-- Negation invariance of `IsBWeyl`. -/
theorem isBWeyl_neg_iff (T : X →L[ℂ] X) : IsBWeyl (-T) ↔ IsBWeyl T := by
  have hstep (A : X →L[ℂ] X) : IsBWeyl A → IsBWeyl (-A) := fun ⟨n, hc, h⟩ ↦
    ⟨n, by rwa [range_neg_pow_eq], rangePowRestrict_neg_eq_conj A n ▸
      (h.neg.comp_equiv _).equiv_comp _⟩
  exact ⟨fun h ↦ neg_neg T ▸ hstep (-T) h, hstep T⟩
/-- Negation invariance of `IsUpperSemiBWeyl`. -/
theorem isUpperSemiBWeyl_neg_iff (T : X →L[ℂ] X) :
    IsUpperSemiBWeyl (-T) ↔ IsUpperSemiBWeyl T := by
  have hstep (A : X →L[ℂ] X) : IsUpperSemiBWeyl A → IsUpperSemiBWeyl (-A) :=
    fun ⟨n, hc, h⟩ ↦ ⟨n, by rwa [range_neg_pow_eq], rangePowRestrict_neg_eq_conj A n ▸
      (((isUpperSemiWeyl_neg_iff _).mpr h).comp_equiv _).equiv_comp _⟩
  exact ⟨fun h ↦ neg_neg T ▸ hstep (-T) h, hstep T⟩
/-- Negation invariance of `IsLowerSemiBWeyl`. -/
theorem isLowerSemiBWeyl_neg_iff (T : X →L[ℂ] X) :
    IsLowerSemiBWeyl (-T) ↔ IsLowerSemiBWeyl T := by
  have hstep (A : X →L[ℂ] X) : IsLowerSemiBWeyl A → IsLowerSemiBWeyl (-A) :=
    fun ⟨n, hc, hdef, hidx⟩ ↦ ⟨n, by rwa [range_neg_pow_eq], ⟨by
      rw [isBanachLowerSemiFredholm_iff, rangePowRestrict_neg_eq_conj,
        ContinuousLinearMap.deficiency_equiv_comp, ContinuousLinearMap.deficiency_comp_equiv,
        deficiency_neg]; exact hdef, by
      rw [rangePowRestrict_neg_eq_conj, ContinuousLinearMap.extendedIndex_equiv_comp,
        ContinuousLinearMap.extendedIndex_comp_equiv, extendedIndex_neg]; exact hidx⟩⟩
  exact ⟨fun h ↦ neg_neg T ▸ hstep (-T) h, hstep T⟩
/-- Shift sign symmetry of `IsUpperSemiBFredholm` between $\mu I - T$ and $T - \mu I$. -/
theorem isUpperSemiBFredholm_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    IsUpperSemiBFredholm (μ • (1 : X →L[ℂ] X) - T) ↔
      IsUpperSemiBFredholm (T - μ • (1 : X →L[ℂ] X)) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isUpperSemiBFredholm_neg_iff]
/-- Shift sign symmetry of `IsUpperSemiBWeyl` between $\mu I - T$ and $T - \mu I$. -/
theorem isUpperSemiBWeyl_smul_one_sub_iff (T : X →L[ℂ] X) (μ : ℂ) :
    IsUpperSemiBWeyl (μ • (1 : X →L[ℂ] X) - T) ↔
      IsUpperSemiBWeyl (T - μ • (1 : X →L[ℂ] X)) := by
  rw [smul_one_sub_eq_neg_sub_smul_one, isUpperSemiBWeyl_neg_iff]

end OperatorClasses

/-! ### 3. Core B-Fredholm and Grabiner--Berkani Theorems -/

section BFredholmTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma finiteDimensional_ker_pow {A : X →L[ℂ] X} (hA : FiniteDimensional ℂ A.ker) :
    ∀ n : ℕ, FiniteDimensional ℂ (A ^ n).ker
  | 0 => by
      change FiniteDimensional ℂ (ContinuousLinearMap.id ℂ X).ker
      rw [LinearMap.ker_eq_bot.mpr Function.injective_id]; infer_instance
  | n + 1 => by
      have hcomp : ((A ^ (n + 1) : X →L[ℂ] X) : Module.End ℂ X) =
          (A : Module.End ℂ X).comp ((A ^ n : X →L[ℂ] X) : Module.End ℂ X) := by rw [pow_succ']; rfl
      change LinearMap.HasFiniteKernel ((A ^ (n + 1) : X →L[ℂ] X) : Module.End ℂ X)
      rw [hcomp]; exact LinearMap.HasFiniteKernel.comp hA (finiteDimensional_ker_pow hA n)

private def geomSumOp (A : X →L[ℂ] X) (μ : ℂ) : ℕ → (X →L[ℂ] X)
  | 0 => 0
  | k + 1 => μ • geomSumOp A μ k + A ^ k
private lemma commute_geomSumOp (A : X →L[ℂ] X) (μ : ℂ) : ∀ k : ℕ, Commute A (geomSumOp A μ k)
  | 0 => Commute.zero_right A
  | k + 1 => ((commute_geomSumOp A μ k).smul_right μ).add_right ((Commute.refl A).pow_right k)
private lemma sub_smul_mul_geomSumOp (A : X →L[ℂ] X) (μ : ℂ) :
    ∀ k : ℕ, (A - μ • (1 : X →L[ℂ] X)) * geomSumOp A μ k = A ^ k - (μ ^ k) • (1 : X →L[ℂ] X)
  | 0 => by simp [geomSumOp]
  | k + 1 => by
      rw [geomSumOp, mul_add, mul_smul_comm, sub_smul_mul_geomSumOp A μ k, sub_mul, ← pow_succ',
        smul_mul_assoc, one_mul, smul_sub, smul_smul, ← pow_succ']; abel
private lemma mem_range_pow_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E) (z : E) :
    z ∈ LinearMap.range ((B : Module.End ℂ E) ^ 1) ↔ z ∈ B.range := by rw [pow_one]
private lemma end_pow_succ_apply (A : X →L[ℂ] X) (n : ℕ) (w : X) :
    (((A : Module.End ℂ X) ^ (n + 1)) w : X) = A (((A : Module.End ℂ X) ^ n) w) := by
  rw [pow_succ', _root_.mul_apply_eq_comp]; rfl

private def rangeRangePowRestrictToFun (A : X →L[ℂ] X) (n : ℕ)
    (z : LinearMap.range (((rangePowRestrict A n :
      LinearMap.range ((A : Module.End ℂ X) ^ n) →L[ℂ]
        LinearMap.range ((A : Module.End ℂ X) ^ n)) :
      Module.End ℂ (LinearMap.range ((A : Module.End ℂ X) ^ n))) ^ 1)) :
    LinearMap.range ((A : Module.End ℂ X) ^ (n + 1)) :=
  ⟨(z.1 : X), by
    obtain ⟨⟨y, ⟨w, hw⟩⟩, hz⟩ := (mem_range_pow_one_iff (rangePowRestrict A n) z.1).mp z.2
    exact ⟨w, (end_pow_succ_apply A n w).trans ((congrArg A hw).trans
      (congrArg (Subtype.val : _ → X) hz))⟩⟩
private def rangeRangePowRestrictInvFun (A : X →L[ℂ] X) (n : ℕ)
    (u : LinearMap.range ((A : Module.End ℂ X) ^ (n + 1))) :
    LinearMap.range (((rangePowRestrict A n :
      LinearMap.range ((A : Module.End ℂ X) ^ n) →L[ℂ]
        LinearMap.range ((A : Module.End ℂ X) ^ n)) :
      Module.End ℂ (LinearMap.range ((A : Module.End ℂ X) ^ n))) ^ 1) :=
  ⟨⟨(u : X), LinearMap.range_pow_succ_le (A : Module.End ℂ X) n u.2⟩,
    (mem_range_pow_one_iff (rangePowRestrict A n) _).mpr <|
      let ⟨w, hw⟩ := u.2
      ⟨⟨((A : Module.End ℂ X) ^ n) w, ⟨w, rfl⟩⟩,
        Subtype.ext ((end_pow_succ_apply A n w).symm.trans hw)⟩⟩
private def rangeRangePowRestrictEquivL (A : X →L[ℂ] X) (n : ℕ) :
    LinearMap.range (((rangePowRestrict A n :
      LinearMap.range ((A : Module.End ℂ X) ^ n) →L[ℂ]
        LinearMap.range ((A : Module.End ℂ X) ^ n)) :
      Module.End ℂ (LinearMap.range ((A : Module.End ℂ X) ^ n))) ^ 1) ≃L[ℂ]
      LinearMap.range ((A : Module.End ℂ X) ^ (n + 1)) :=
  { toLinearEquiv :=
      { toFun := rangeRangePowRestrictToFun A n, invFun := rangeRangePowRestrictInvFun A n
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

private lemma rangePow_perturbed_invariants (A : X →L[ℂ] X) (n : ℕ) {μ : ℂ} (hμ : μ ≠ 0) :
    let Y := LinearMap.range ((A : Module.End ℂ X) ^ n)
    let B : X →L[ℂ] X := A - μ • (1 : X →L[ℂ] X)
    let B_Y : Y →L[ℂ] Y := rangePowRestrict A n - μ • (1 : Y →L[ℂ] Y)
    (IsClosed (B_Y.range : Set Y) → IsClosed (B.range : Set X)) ∧
      (FiniteDimensional ℂ B.ker ↔ FiniteDimensional ℂ B_Y.ker) ∧
      (B.range.CoFG ↔ B_Y.range.CoFG) ∧ B.extendedIndex = B_Y.extendedIndex := by
  intro Y B B_Y; have hμn : μ ^ n ≠ 0 := pow_ne_zero n hμ
  let R : X →L[ℂ] X := (μ ^ n)⁻¹ • geomSumOp A μ n
  let S : X →L[ℂ] X := (μ ^ n)⁻¹ • (A ^ n)
  have hcomm_AG : Commute A (geomSumOp A μ n) := commute_geomSumOp A μ n
  have hcomm_BR : Commute B R :=
    (hcomm_AG.sub_left ((Commute.one_left _).smul_left μ)).smul_right (μ ^ n)⁻¹
  have hcomm_BS : Commute B S :=
    (((Commute.refl A).pow_right n).sub_left
      ((Commute.one_left _).smul_left μ)).smul_right (μ ^ n)⁻¹
  have hBR_eq (x : X) : B (R x) = S x - x := by
    change (B * R) x = S x - x
    have hmul : B * R = (μ ^ n)⁻¹ • (A ^ n - (μ ^ n) • (1 : X →L[ℂ] X)) := by
      dsimp [R, B]; rw [mul_smul_comm, sub_smul_mul_geomSumOp]
    rw [hmul, smul_sub, smul_smul, inv_mul_cancel₀ hμn, one_smul]; rfl
  have hdecomp (x : X) : x = S x - B (R x) := by rw [hBR_eq]; abel
  have hS_mem (x : X) : S x ∈ Y :=
    ⟨(μ ^ n)⁻¹ • x, by rw [map_smul, ← ContinuousLinearMap.toLinearMap_pow]; rfl⟩
  let s : X →L[ℂ] Y := S.codRestrict Y hS_mem
  have hR_mem {y : X} (hy : y ∈ Y) : R y ∈ Y := by
    obtain ⟨w, rfl⟩ := hy
    have hc : Commute (A ^ n) R := (hcomm_AG.pow_left n).smul_right (μ ^ n)⁻¹
    exact ⟨R w, by rw [← ContinuousLinearMap.toLinearMap_pow]; exact DFunLike.congr_fun hc.eq w⟩
  have hker_mem {x : X} (hx : x ∈ B.ker) : x ∈ Y := by
    have hBRx : B (R x) = 0 := by
      change (B * R) x = 0
      rw [DFunLike.congr_fun hcomm_BR.eq x, _root_.mul_apply_eq_comp, show B x = 0 from hx,
        map_zero]
    rw [hdecomp x, hBRx, sub_zero]; exact hS_mem x
  let eKer : B.ker ≃ₗ[ℂ] B_Y.ker :=
    { toFun := fun x ↦ ⟨⟨(x : X), hker_mem x.2⟩, LinearMap.mem_ker.mpr (Subtype.ext x.2)⟩
      invFun := fun y ↦ ⟨(y.1 : X), LinearMap.mem_ker.mpr
        (congrArg (Subtype.val : Y → X) (LinearMap.mem_ker.mp y.2))⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrange_pre (z : X) : z ∈ B.range ↔ s z ∈ B_Y.range :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨s x, Subtype.ext ((DFunLike.congr_fun hcomm_BS.eq x).trans (congrArg S hx))⟩,
      fun ⟨y, hy⟩ ↦ by
        have hy' : B (y : X) = S z := congrArg (Subtype.val : Y → X) hy
        rw [hdecomp z, ← hy']; exact B.range.sub_mem ⟨(y : X), rfl⟩ ⟨R z, rfl⟩⟩
  have hclosed_imp (hcl : IsClosed (B_Y.range : Set Y)) : IsClosed (B.range : Set X) :=
    (Set.ext hrange_pre : (B.range : Set X) = s ⁻¹' (B_Y.range : Set Y)) ▸
      hcl.preimage s.continuous
  let ιQ : Y →ₗ[ℂ] (X ⧸ B.range) := B.range.mkQ.comp Y.subtype
  have hιQ_surj : Function.Surjective ιQ := fun q ↦
    let ⟨x, hx⟩ := B.range.mkQ_surjective q
    ⟨s x, hx ▸ (Submodule.Quotient.eq _).mpr ⟨R x, hBR_eq x⟩⟩
  have hker_ιQ : LinearMap.ker ιQ = B_Y.range := by
    ext y; simp only [ιQ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hyB ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨(w : X), congrArg (Subtype.val : Y → X) hw⟩⟩
    let ry : Y := ⟨R (y : X), hR_mem y.2⟩
    exact (Subtype.ext (hdecomp (y : X)) : y = s (y : X) - B_Y ry) ▸
      B_Y.range.sub_mem ((hrange_pre (y : X)).mp hyB) ⟨ry, rfl⟩
  let eCoker : (Y ⧸ B_Y.range) ≃ₗ[ℂ] (X ⧸ B.range) :=
    (Submodule.quotEquivOfEq _ _ hker_ιQ.symm).trans
      (LinearMap.quotKerEquivOfSurjective ιQ hιQ_surj)
  have hker_iff : FiniteDimensional ℂ B.ker ↔ FiniteDimensional ℂ B_Y.ker :=
    ⟨fun _ ↦ eKer.finiteDimensional, fun _ ↦ eKer.symm.finiteDimensional⟩
  have hcoker_iff : B.range.CoFG ↔ B_Y.range.CoFG :=
    ⟨fun _ ↦ eCoker.symm.finiteDimensional, fun _ ↦ eCoker.finiteDimensional⟩
  refine ⟨hclosed_imp, hker_iff, hcoker_iff, ?_⟩; classical
  by_cases hk : FiniteDimensional ℂ B_Y.ker <;> by_cases hc : B_Y.range.CoFG
  · rw [B.extendedIndex_of_finite_ker_coker (hker_iff.mpr hk) (hcoker_iff.mpr hc),
      B_Y.extendedIndex_of_finite_ker_coker hk hc, B.index_eq_finrank_sub,
      B_Y.index_eq_finrank_sub, eKer.finrank_eq, eCoker.symm.finrank_eq]
  · rw [(B.extendedIndex_eq_bot_iff).mpr ⟨hker_iff.mpr hk, mt hcoker_iff.mp hc⟩,
      (B_Y.extendedIndex_eq_bot_iff).mpr ⟨hk, hc⟩]
  · rw [(B.extendedIndex_eq_top_iff).mpr ⟨mt hker_iff.mp hk, hcoker_iff.mpr hc⟩,
      (B_Y.extendedIndex_eq_top_iff).mpr ⟨hk, hc⟩]
  · rw [B.extendedIndex_def, B_Y.extendedIndex_def, ite_eq_right (mt hker_iff.mp hk),
      ite_eq_right (mt hcoker_iff.mp hc), ite_eq_right hk, ite_eq_right hc]

variable [CompleteSpace X]

/-- **Finite-kernel upgrade for upper semi B-Fredholm operators**: if $A \in \mathcal{L}(X)$ is
upper semi B-Fredholm and $\alpha(A) < \infty$, then $A$ is upper semi-Fredholm. -/
theorem IsUpperSemiBFredholm.isUpperSemiFredholm_of_nullity_lt_top
    {A : X →L[ℂ] X} (hA : IsUpperSemiBFredholm A) (hker : A.nullity < ⊤) :
    A.IsUpperSemiFredholm := by
  have hfinA : FiniteDimensional ℂ A.ker := A.nullity_lt_top_iff.mp hker
  obtain ⟨n, hc, hAn⟩ := hA; rcases n with _ | m
  · exact (isUpperSemiFredholm_rangePowRestrict_zero_iff A).mp hAn
  · have hc_pow : IsClosed ((A ^ (m + 1)).range : Set X) := by
      simpa [ContinuousLinearMap.toLinearMap_pow] using hc
    have hfin_pow : FiniteDimensional ℂ (A ^ (m + 1)).ker :=
      finiteDimensional_ker_pow hfinA (m + 1)
    have hup_pow : (A ^ (m + 1)).IsUpperSemiFredholm :=
      .of_isClosed_range_of_finite_ker (A ^ (m + 1)) hc_pow hfin_pow
    obtain ⟨M, hM⟩ := hup_pow.closedComplemented_ker.exists_isTopCompl
    obtain ⟨C, hC, hbound⟩ := (A ^ (m + 1)).exists_norm_le_mul_norm_of_mem hc_pow hM
    let : CompleteSpace M := hM.isClosed'.completeSpace_coe
    let C' : ℝ := C * (‖A ^ m‖ + 1); have hC' : 0 < C' := by positivity
    have hAM (x : X) (hx : x ∈ M) : ‖x‖ ≤ C' * ‖A x‖ := by
      have h1 : (A ^ (m + 1)) x = (A ^ m) (A x) := by rw [pow_succ]; rfl
      have h2 : ‖(A ^ (m + 1)) x‖ ≤ (‖A ^ m‖ + 1) * ‖A x‖ :=
        h1 ▸ ((A ^ m).le_opNorm (A x)).trans (by nlinarith [norm_nonneg (A x)])
      exact (hbound x hx).trans ((mul_le_mul_of_nonneg_left h2 hC.le).trans_eq (by ring))
    let AM : M →L[ℂ] X := A.comp M.subtypeL
    have hanti : AntilipschitzWith (Real.toNNReal C') AM :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        simpa [dist_eq_norm, ← map_sub, AM, Real.coe_toNNReal C' hC'.le] using
          hAM ((x : X) - (y : X)) (M.sub_mem x.2 y.2)
    have hAM_closed : IsClosed ((Submodule.map (A : X →ₗ[ℂ] X) M) : Set X) := by
      convert hanti.isClosed_range AM.uniformContinuous using 1; ext z; simp [AM]
    have hrange_closed : IsClosed (A.range : Set X) := by
      rw [← Submodule.map_top (A : X →ₗ[ℂ] X), ← hM.isCompl.symm.sup_eq_top, Submodule.map_sup]
      exact Submodule.isClosed_sup_finiteDimensional _ _ hAM_closed
    exact .of_isClosed_range_of_finite_ker A hrange_closed hfinA

/-- Powers of an upper semi-Fredholm operator on a Banach space remain upper semi-Fredholm. -/
theorem IsUpperSemiFredholm.pow {A : X →L[ℂ] X} (hA : A.IsUpperSemiFredholm) :
    ∀ n : ℕ, (A ^ n).IsUpperSemiFredholm
  | 0 => ContinuousLinearMap.IsFredholm.id.isUpperSemiFredholm
  | n + 1 => pow_succ' A n ▸ hA.comp (IsUpperSemiFredholm.pow hA n)

/-- If $A \in \Phi_+(X)$, then $\mathrm{ran}(A^n)$ is closed for every $n \in \mathbb{N}$. -/
theorem IsUpperSemiFredholm.isClosed_range_pow {A : X →L[ℂ] X} (hA : A.IsUpperSemiFredholm)
    (n : ℕ) : IsClosed (LinearMap.range ((A : Module.End ℂ X) ^ n) : Set X) := by
  simpa [ContinuousLinearMap.toLinearMap_pow] using (IsUpperSemiFredholm.pow hA n).isClosed_range

/-- If $A \in \Phi_+(X)$, then $A_{[n]} \in \Phi_+(A^n(X))$ for every $n \in \mathbb{N}$. -/
theorem IsUpperSemiFredholm.isUpperSemiFredholm_rangePowRestrict {A : X →L[ℂ] X}
    (hA : A.IsUpperSemiFredholm) (n : ℕ) : (rangePowRestrict A n).IsUpperSemiFredholm := by
  let Y := LinearMap.range ((A : Module.End ℂ X) ^ n)
  let : CompleteSpace Y := (IsUpperSemiFredholm.isClosed_range_pow hA n).completeSpace_coe
  have := hA.finite_ker
  let ι : (rangePowRestrict A n).ker →ₗ[ℂ] A.ker :=
    { toFun := fun y ↦ ⟨(y.1 : X), LinearMap.mem_ker.mpr
        (congrArg Subtype.val (LinearMap.mem_ker.mp y.2))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfin : FiniteDimensional ℂ (rangePowRestrict A n).ker :=
    FiniteDimensional.of_injective ι fun u v h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : A.ker → X) h))
  have hrange_eq : ((rangePowRestrict A n).range : Set Y) =
      (Subtype.val : Y → X) ⁻¹' (LinearMap.range ((A : Module.End ℂ X) ^ (n + 1)) : Set X) := by
    ext ⟨y, hy⟩
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_preimage]
    exact ⟨fun ⟨⟨z, ⟨w, hw⟩⟩, hz⟩ ↦
        ⟨w, (end_pow_succ_apply A n w).trans ((congrArg A hw).trans (congrArg Subtype.val hz))⟩,
      fun ⟨w, hw⟩ ↦ ⟨⟨((A : Module.End ℂ X) ^ n) w, ⟨w, rfl⟩⟩,
        Subtype.ext ((end_pow_succ_apply A n w).symm.trans hw)⟩⟩
  exact .of_isClosed_range_of_finite_ker (rangePowRestrict A n)
    (hrange_eq ▸ (IsUpperSemiFredholm.isClosed_range_pow hA (n + 1)).preimage
      continuous_subtype_val) hfin

private lemma extendedIndex_rangePowRestrict_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {B : E →L[ℂ] E} (hB : B.IsUpperSemiFredholm) :
    (rangePowRestrict B 1).extendedIndex = B.extendedIndex := by
  let Y₁ := LinearMap.range ((B : Module.End ℂ E) ^ 1)
  let B₁ := rangePowRestrict B 1
  have hkerB : FiniteDimensional ℂ B.ker := hB.finite_ker
  have hkerB₁ : FiniteDimensional ℂ B₁.ker :=
    (IsUpperSemiFredholm.isUpperSemiFredholm_rangePowRestrict hB 1).finite_ker
  let b₁ : E →ₗ[ℂ] Y₁ :=
    { toFun := fun x ↦ ⟨B x, (mem_range_pow_one_iff B (B x)).mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add B x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul B c x) }
  have hb₁_surj : Function.Surjective b₁ := fun ⟨y, hy⟩ ↦
    let ⟨x, hx⟩ := (mem_range_pow_one_iff B y).mp hy; ⟨x, Subtype.ext hx⟩
  let φ : E →ₗ[ℂ] (Y₁ ⧸ B₁.range) := B₁.range.mkQ.comp b₁
  have hφ_surj : Function.Surjective φ := B₁.range.mkQ_surjective.comp hb₁_surj
  have hkerφ : LinearMap.ker φ = B.range ⊔ B.ker := by
    ext x; simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · refine Submodule.mem_sup.mpr ⟨(y : E), (mem_range_pow_one_iff B (y : E)).mp y.2,
        x - (y : E), ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub]; change B x - B (y : E) = 0
      rw [show B (y : E) = B x from congrArg Subtype.val hy, sub_self]
    · obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨v, (mem_range_pow_one_iff B v).mpr hv⟩, Subtype.ext ?_⟩
      change B v = B (v + k); rw [map_add, show B k = 0 from hk, add_zero]
  let Φ : (E ⧸ B.range) →ₗ[ℂ] (Y₁ ⧸ B₁.range) := B.range.liftQ φ (hkerφ ▸ le_sup_left)
  have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp <| by
    rw [Submodule.range_liftQ, LinearMap.range_eq_top.mpr hφ_surj]
  let ψ : B.ker →ₗ[ℂ] (E ⧸ B.range) := B.range.mkQ.domRestrict B.ker
  have hkerΦ_eq : LinearMap.ker Φ = LinearMap.range ψ := by
    rw [Submodule.ker_liftQ, hkerφ, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
    ext q; simp [ψ]
  have : FiniteDimensional ℂ (LinearMap.ker Φ) := by rw [hkerΦ_eq]; infer_instance
  let eKer : LinearMap.ker ψ ≃ₗ[ℂ] B₁.ker :=
    { toFun := fun u ↦ ⟨⟨(u.1 : E), (mem_range_pow_one_iff B (u.1 : E)).mpr <| by
        have hu := u.2
        rwa [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hu⟩, LinearMap.mem_ker.mpr (Subtype.ext u.1.2)⟩
      invFun := fun v ↦ ⟨⟨(v.1 : E), congrArg Subtype.val (LinearMap.mem_ker.mp v.2)⟩, by
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact (mem_range_pow_one_iff B (v.1 : E)).mp v.1.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfinrank_ψ :
      Module.finrank ℂ (LinearMap.ker Φ) + Module.finrank ℂ B₁.ker = Module.finrank ℂ B.ker := by
    rw [hkerΦ_eq, ← eKer.finrank_eq]; exact ψ.finrank_range_add_finrank_ker
  have hcofg_iff : B.range.CoFG ↔ B₁.range.CoFG :=
    ⟨fun hc ↦ by
      have : FiniteDimensional ℂ (E ⧸ B.range) := hc; exact Module.Finite.of_surjective Φ hΦ_surj,
      fun hc₁ ↦ by
        have : FiniteDimensional ℂ (Y₁ ⧸ B₁.range) := hc₁
        have : FiniteDimensional ℂ ((E ⧸ B.range) ⧸ LinearMap.ker Φ) :=
          (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm.finiteDimensional
        exact Module.Finite.of_submodule_quotient (LinearMap.ker Φ)⟩
  by_cases hc : B.range.CoFG
  · have hc₁ : B₁.range.CoFG := hcofg_iff.mp hc
    have : FiniteDimensional ℂ (E ⧸ B.range) := hc
    have : FiniteDimensional ℂ (Y₁ ⧸ B₁.range) := hc₁
    have hfinrank_Φ := Φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top] at hfinrank_Φ
    rw [B₁.extendedIndex_of_finite_ker_coker hkerB₁ hc₁,
      B.extendedIndex_of_finite_ker_coker hkerB hc, B₁.index_eq_finrank_sub, B.index_eq_finrank_sub]
    have hidx : (Module.finrank ℂ B₁.ker : ℤ) - Module.finrank ℂ (Y₁ ⧸ B₁.range) =
        (Module.finrank ℂ B.ker : ℤ) - Module.finrank ℂ (E ⧸ B.range) := by omega
    rw [hidx]
  · rw [(B₁.extendedIndex_eq_bot_iff).mpr ⟨hkerB₁, mt hcofg_iff.mpr hc⟩,
      (B.extendedIndex_eq_bot_iff).mpr ⟨hkerB, hc⟩]

/-- **Berkani index invariance on $\Phi_+$**: if $A \in \Phi_+(X)$, then for all $n \in \mathbb{N}$
the restriction $A_{[n]}$ has the same extended Fredholm index as $A$. -/
theorem IsUpperSemiFredholm.extendedIndex_rangePowRestrict {A : X →L[ℂ] X}
    (hA : A.IsUpperSemiFredholm) : ∀ n : ℕ, (rangePowRestrict A n).extendedIndex = A.extendedIndex
  | 0 => extendedIndex_rangePowRestrict_zero A
  | n + 1 => by
      let : CompleteSpace (LinearMap.range ((A : Module.End ℂ X) ^ n)) :=
        (IsUpperSemiFredholm.isClosed_range_pow hA n).completeSpace_coe
      let e := rangeRangePowRestrictEquivL A n
      rw [show rangePowRestrict A (n + 1) = (e : _ →L[ℂ] _).comp
          ((rangePowRestrict (rangePowRestrict A n) 1).comp (e.symm : _ →L[ℂ] _)) by ext u; rfl,
        ContinuousLinearMap.extendedIndex_equiv_comp, ContinuousLinearMap.extendedIndex_comp_equiv,
        extendedIndex_rangePowRestrict_one
          (IsUpperSemiFredholm.isUpperSemiFredholm_rangePowRestrict hA n),
        IsUpperSemiFredholm.extendedIndex_rangePowRestrict hA n]

/-- If $A \in \Phi_+(X)$ and $A$ is upper semi B-Weyl, then $A$ is upper semi-Weyl. -/
theorem IsUpperSemiFredholm.isUpperSemiWeyl_of_isUpperSemiBWeyl {A : X →L[ℂ] X}
    (hA : A.IsUpperSemiFredholm) (hBW : IsUpperSemiBWeyl A) : A.IsUpperSemiWeyl := by
  obtain ⟨n, -, hAn⟩ := hBW
  exact ⟨hA, (IsUpperSemiFredholm.extendedIndex_rangePowRestrict hA n).symm.trans_le
    hAn.extendedIndex_le_zero⟩

/-- **Grabiner--Berkani punctured-disc stability**: if $\mathrm{ran}(A^n)$ is closed and
$A_{[n]} \in \Phi_+(A^n(X))$, then there exists $\varepsilon > 0$ such that for every
$0 < \|\mu\| < \varepsilon$, $A - \mu I \in \Phi_+(X)$ and
$\mathrm{ind}(A - \mu I) = \mathrm{ind}(A_{[n]})$. -/
theorem IsUpperSemiBFredholm.exists_pos_punctured_isUpperSemiFredholm_and_extendedIndex_eq
    {A : X →L[ℂ] X} {n : ℕ}
    (hc : IsClosed (LinearMap.range ((A : Module.End ℂ X) ^ n) : Set X))
    (hAn : (rangePowRestrict A n).IsUpperSemiFredholm) :
    ∃ ε > 0, ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < ε →
      (A - μ • (1 : X →L[ℂ] X)).IsUpperSemiFredholm ∧
        (A - μ • (1 : X →L[ℂ] X)).extendedIndex = (rangePowRestrict A n).extendedIndex := by
  let Y := LinearMap.range ((A : Module.End ℂ X) ^ n)
  let : CompleteSpace Y := hc.completeSpace_coe
  obtain ⟨ε, hε, hball⟩ := hAn.exists_pos_norm_sub_lt
  refine ⟨ε, hε, fun μ hpos hlt ↦ ?_⟩
  let B_Y : Y →L[ℂ] Y := rangePowRestrict A n - μ • (1 : Y →L[ℂ] Y)
  have hnorm : ‖B_Y - rangePowRestrict A n‖ < ε := by
    rw [show B_Y - rangePowRestrict A n = -(μ • (1 : Y →L[ℂ] Y)) by dsimp [B_Y]; abel]
    calc ‖-(μ • (1 : Y →L[ℂ] Y))‖
        = ‖μ • (1 : Y →L[ℂ] Y)‖ := by simp only [norm_neg]
      _ = ‖μ‖ * ‖(1 : Y →L[ℂ] Y)‖ := norm_smul μ (1 : Y →L[ℂ] Y)
      _ ≤ ‖μ‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg μ)
      _ < ε := by simpa using hlt
  obtain ⟨hBY_up, -, hBY_idx⟩ := hball B_Y hnorm
  obtain ⟨hcl_imp, hker_iff, -, hidx_eq⟩ :=
    rangePow_perturbed_invariants A n (norm_pos_iff.mp hpos)
  exact ⟨.of_isClosed_range_of_finite_ker _ (hcl_imp hBY_up.isClosed_range)
    (hker_iff.mpr hBY_up.finite_ker), hidx_eq.trans hBY_idx⟩

/-- If $A$ is upper semi B-Fredholm and $A - \mu I$ is upper semi-Weyl on $0 < \|\mu\| <
\varepsilon$, then $A$ is upper semi B-Weyl. -/
theorem IsUpperSemiBFredholm.isUpperSemiBWeyl_of_punctured_isUpperSemiWeyl
    {A : X →L[ℂ] X} (hA : IsUpperSemiBFredholm A)
    (hpunct : ∃ ε > 0, ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < ε →
      (A - μ • (1 : X →L[ℂ] X)).IsUpperSemiWeyl) : IsUpperSemiBWeyl A := by
  obtain ⟨n, hc, hAn⟩ := hA
  obtain ⟨ε₁, hε₁, hball₁⟩ :=
    IsUpperSemiBFredholm.exists_pos_punctured_isUpperSemiFredholm_and_extendedIndex_eq hc hAn
  obtain ⟨ε₂, hε₂, hball₂⟩ := hpunct
  let r : ℝ := min ε₁ ε₂ / 2
  have hr : 0 < r := half_pos (lt_min hε₁ hε₂)
  have hnormμ : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hlt : r < min ε₁ ε₂ := half_lt_self (lt_min hε₁ hε₂)
  have hpos : 0 < ‖(r : ℂ)‖ := hnormμ.symm ▸ hr
  have hlt₁ : ‖(r : ℂ)‖ < ε₁ := hnormμ.symm ▸ hlt.trans_le (min_le_left _ _)
  have hlt₂ : ‖(r : ℂ)‖ < ε₂ := hnormμ.symm ▸ hlt.trans_le (min_le_right _ _)
  exact ⟨n, hc, ⟨hAn, (hball₁ (r : ℂ) hpos hlt₁).2 ▸
    (hball₂ (r : ℂ) hpos hlt₂).extendedIndex_le_zero⟩⟩

/-- Every upper semi-Browder operator on a Banach space is left Drazin invertible. -/
theorem IsUpperSemiBrowder.isLeftDrazinInvertible {T : X →L[ℂ] X} (hT : IsUpperSemiBrowder T) :
    IsLeftDrazinInvertible T := by
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp ((Module.End.ascent_lt_top_iff _).mpr hT.2).ne
  exact ⟨p, hp.symm, IsUpperSemiFredholm.isClosed_range_pow hT.1 (p + 1)⟩

end BFredholmTheory

end Papers.arxiv_2402_10170
